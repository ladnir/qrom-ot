#include "eight_rows.hpp"
#include "rows.hpp"
#include "compact_rows.hpp"
#include "sender_profile.hpp"
#include "sender_fft.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>

#include <openssl/crypto.h>
#include <openssl/rand.h>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

namespace qrom_ot::rows {
namespace {

constexpr int q = modulus;
int residue(std::int64_t x) {
    const int r = static_cast<int>(x % q);
    return r + (r < 0) * q;
}

template<std::size_t N>
void fill_random(std::array<std::uint8_t, N>& block) {
    if (RAND_bytes(block.data(), static_cast<int>(N)) != 1)
        throw std::runtime_error("row random generation failed");
}

class RandomWords {
    // Fresh words from the DRBG. A shared eight-way head needs three refills.
    std::array<std::uint8_t, 6400> block_;
    std::size_t pos_ = block_.size();

    unsigned next() {
        if (pos_ == block_.size()) {
            fill_random(block_);
            pos_ = 0;
        }
        const unsigned word = block_[pos_] | (unsigned(block_[pos_ + 1]) << 8);
        pos_ += 2;
        return word;
    }
public:
    ~RandomWords() { OPENSSL_cleanse(block_.data(), block_.size()); }

    template<unsigned Range>
    int uniform() {
        constexpr unsigned cutoff = (65536 / Range) * Range;
        unsigned v;
        do { v = next(); } while (v >= cutoff);
        return static_cast<int>(v % Range);
    }
};

using Centered = std::array<std::int16_t, degree>;

Centered centered(const Poly& poly) {
    Centered result;
    for (std::size_t i = 0; i < degree; ++i) {
        const int x = poly[i];
        result[i] = static_cast<std::int16_t>(x - (x > q / 2) * q);
    }
    return result;
}

// A window at offset 511-k contains the signed, reversed coefficients
// required for coefficient k of a negacyclic product.
struct Kernel {
    std::array<std::int16_t, 2 * degree> words;
    void set(std::size_t i, int v) {
        words[degree - 1 - i] = static_cast<std::int16_t>(v);
        words[2 * degree - 1 - i] = static_cast<std::int16_t>(-v);
    }
};

int coefficient(const Centered& factor, const Kernel& kernel, std::size_t k) {
    const auto* window = kernel.words.data() + degree - 1 - k;
    // All partial sums fit int32, even for 512 * 21612 * 102.
#if defined(__AVX2__)
    __m256i a = _mm256_setzero_si256(), b = a;
    __m256i c = a, d = a;
    auto madd = [&](std::size_t i) {
        const auto f = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(factor.data() + i));
        const auto g = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(window + i));
        return _mm256_madd_epi16(f, g);
    };
    for (std::size_t i = 0; i < degree; i += 64) {
        a = _mm256_add_epi32(a, madd(i));
        b = _mm256_add_epi32(b, madd(i + 16));
        c = _mm256_add_epi32(c, madd(i + 32));
        d = _mm256_add_epi32(d, madd(i + 48));
    }
    a = _mm256_add_epi32(_mm256_add_epi32(a,b), _mm256_add_epi32(c,d));
    auto lo = _mm_add_epi32(_mm256_castsi256_si128(a), _mm256_extracti128_si256(a, 1));
    lo = _mm_add_epi32(lo, _mm_shuffle_epi32(lo, 0x4e));
    lo = _mm_add_epi32(lo, _mm_shuffle_epi32(lo, 0xb1));
    return _mm_cvtsi128_si32(lo);
#else
    int result = 0;
    for (std::size_t i = 0; i < degree; ++i)
        result += int(factor[i]) * window[i];
    return result;
#endif
}

template<std::size_t N>
void accumulate(const Poly& poly, const Kernel& kernel, std::array<std::int64_t, N>& out) {
    static_assert(N <= degree);
    const auto f = centered(poly);
    std::size_t k = 0;
#if defined(__AVX2__)
    // Four consecutive coefficients share each loaded polynomial vector.
    // Both 512 * 32718 * 66 and 512 * 21612 * 102 fit int32.
    for (; k + 4 <= N; k += 4) {
        const auto* w = kernel.words.data() + degree - 1 - k;
        __m256i a = _mm256_setzero_si256(), b = a, c = a, d = a;
        for (unsigned j = 0; j < degree; j += 16) {
            const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(f.data() + j));
            auto madd = [&](const std::int16_t* p, __m256i acc) {
                const auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(p));
                return _mm256_add_epi32(acc, _mm256_madd_epi16(x, y));
            };
            a = madd(w + j, a);
            b = madd(w + j - 1, b);
            c = madd(w + j - 2, c);
            d = madd(w + j - 3, d);
        }
        const auto pairs = _mm256_hadd_epi32(_mm256_hadd_epi32(a,b), _mm256_hadd_epi32(c,d));
        const auto sums = _mm_add_epi32(_mm256_castsi256_si128(pairs), _mm256_extracti128_si256(pairs,1));
        auto* dst = reinterpret_cast<__m256i*>(out.data() + k);
        _mm256_storeu_si256(dst, _mm256_add_epi64(_mm256_loadu_si256(dst), _mm256_cvtepi32_epi64(sums)));
    }
#endif
    for (; k < N; ++k)
        out[k] += coefficient(f, kernel, k);
}

struct Code {
    std::array<std::uint8_t, code_bits> bit;
};

Code hamming(const Label& label) {
    Code code{};
    unsigned parity = 0, data = 0;
    for (unsigned pos = 1; pos <= code_bits; ++pos) {
        if ((pos & (pos - 1)) == 0) continue;
        const unsigned bit = (label[data / 8] >> (data % 8)) & 1;
        code.bit[pos - 1] = static_cast<std::uint8_t>(bit);
        parity ^= pos & (0u - bit);
        ++data;
    }
    for (unsigned k = 0; k < 9; ++k)
        code.bit[(1u << k) - 1] = (parity >> k) & 1;
    return code;
}

Label unham(const Code& code) {
    unsigned syndrome = 0;
    for (unsigned pos = 1; pos <= code_bits; ++pos)
        syndrome ^= pos & (0u - unsigned(code.bit[pos - 1]));
    Label label{};
    unsigned data = 0;
    for (unsigned pos = 1; pos <= code_bits; ++pos) {
        if ((pos & (pos - 1)) == 0) continue;
        unsigned bit = code.bit[pos - 1] ^ unsigned(pos == syndrome);
        label[data / 8] |= static_cast<std::uint8_t>(bit << (data % 8));
        ++data;
    }
    return label;
}

template<unsigned M,unsigned Modulus=q>
unsigned quantize(std::int64_t input, RandomWords& rng) {
    const int jitter = rng.uniform<M>() - int(M / 2);
    const int r = input % static_cast<int>(Modulus);
    const int scaled = int(M) * (r + (r < 0) * int(Modulus)) + jitter + (Modulus - 1) / 2;
    return (scaled / Modulus) % M;
}

} // namespace

Key keygen(const Matrix& matrix, Secret& secret) {
    std::array<std::uint8_t, 5 * degree / 4> coins;
    fill_random(coins);
    auto cbd = [&](std::size_t i) {
        const int pair = coins[i / 4] >> (2 * (i % 4));
        return (pair & 1) - ((pair >> 1) & 1);
    };
    std::array<Kernel, 2> kernels;
    for (std::size_t j = 0; j < 2; ++j)
        for (std::size_t k = 0; k < degree; ++k) {
            secret[j][k] = static_cast<std::int8_t>(cbd(j * degree + k));
            kernels[j].set(k, secret[j][k]);
        }
    Key pub;
    for (std::size_t i = 0; i < 3; ++i) {
        std::array<std::int64_t, degree> out{};
        for (std::size_t j = 0; j < 2; ++j)
            accumulate(matrix[i][j], kernels[j], out);
        for (std::size_t k = 0; k < degree; ++k)
            pub[i][k] = static_cast<std::uint16_t>(residue(out[k] + cbd((2 + i) * degree + k)));
    }
    OPENSSL_cleanse(coins.data(), coins.size());
    OPENSSL_cleanse(kernels.data(), sizeof(kernels));
    return pub;
}

template<bool Soft, class Offsets>
auto encrypt_row(const Matrix& matrix, const std::array<Key,2>& keys,
                 const HeadOffset& head_offset, const Offsets& tail_offsets,
                 const std::array<Label,2>& labels) {
    constexpr unsigned tape_range=Soft ? 65 : 133;
    constexpr unsigned prime=Soft ? compact::q : modulus;
    constexpr unsigned head_bins=Soft ? compact::head_bins : 360;
    constexpr unsigned tail_bins=Soft ? compact::tail_bins : 8;
    constexpr unsigned width=Soft ? compact::length : code_bits;
    RandomWords rng;
#ifdef QROM_OT_ROW_FFT
    std::array<fft::Spectrum,3> tape;
    for (auto& spectrum : tape) {
        fft::Noise noise;
        for (auto& v : noise) v = static_cast<std::int16_t>(rng.uniform<tape_range>() - int(tape_range/2));
        {
            QROM_SENDER_TIMER(products);
            spectrum = fft::transform_noise(noise);
        }
        OPENSSL_cleanse(noise.data(), sizeof(noise));
    }
#else
    std::array<Kernel, 3> tape;
    for (auto& k : tape)
        for (std::size_t i = 0; i < degree; ++i)
            k.set(i, rng.uniform<tape_range>() - int(tape_range/2));
#endif
    auto dot = [&](std::array<const Poly*,3> factors, auto& out) {
        QROM_SENDER_TIMER(products);
#ifdef QROM_OT_ROW_FFT
        fft::dot(tape, factors, out);
#else
        for (unsigned i = 0; i < 3; ++i) accumulate(*factors[i], tape[i], out);
#endif
    };
    std::conditional_t<Soft,compact::Bins,Bins> bins;
    for (std::size_t j = 0; j < 2; ++j) {
        std::array<std::int64_t, degree> out{};
        dot({&matrix[0][j], &matrix[1][j], &matrix[2][j]}, out);
        for (std::size_t k = 0; k < degree; ++k)
            bins.head[j][k] = static_cast<std::uint16_t>(quantize<head_bins,prime>(out[k] + head_offset[j][k], rng));
    }
    for (std::size_t a = 0; a < 2; ++a) {
        std::array<std::int64_t,width> out{};
        const auto c = [&] {
            if constexpr (Soft) return compact::encode(labels[a]);
            else return hamming(labels[a]).bit;
        }();
        dot({&keys[a][0], &keys[a][1], &keys[a][2]}, out);
        for (std::size_t k = 0; k < width; ++k)
            bins.tail[a][k] = (quantize<tail_bins,prime>(out[k] + tail_offsets[a][k], rng) + (tail_bins/2)*c[k]) % tail_bins;
    }
    OPENSSL_cleanse(tape.data(), sizeof(tape));
    return pack(bins);
}

Packed encrypt(const Matrix& matrix, const std::array<Key, 2>& keys,
               const HeadOffset& head_offset, const TailOffsets& tail_offsets,
               const std::array<Label, 2>& labels) {
    return encrypt_row<false>(matrix,keys,head_offset,tail_offsets,labels);
}

Label decrypt(const Secret& secret, unsigned branch, const HeadOffset& head_offset,
              const TailOffsets& tail_offsets, const Packed& ciphertext) {
    if (branch >= 2) throw std::invalid_argument("invalid receiver choice");
    const Bins bins = unpack(ciphertext);
    std::array<std::int64_t, code_bits> head{}, offset{};
    for (std::size_t i = 0; i < 2; ++i) {
        Kernel k;
        for (std::size_t j = 0; j < degree; ++j) k.set(j, secret[i][j]);
        accumulate(bins.head[i], k, head);
        accumulate(head_offset[i], k, offset);
        OPENSSL_cleanse(&k, sizeof(k));
    }
    // Scale by 360, the common denominator for both quantizers. Circular
    // nearest-neighbour decoding picks zero on either boundary.
    constexpr int circle = q * 360;
    const unsigned mask = 0u - branch;
    Code code;
    for (std::size_t k = 0; k < code_bits; ++k) {
        const int tail = (bins.tail[0][k] & ~mask) | (bins.tail[1][k] & mask);
        const int d = (tail_offsets[0][k] & ~mask) | (tail_offsets[1][k] & mask);
        const auto scaled = std::int64_t(q) * (45 * tail - head[k]) + 360 * (offset[k] - d);
        const int r = static_cast<int>(scaled % circle);
        const int x = r + (r < 0) * circle;
        code.bit[k] = (x > circle / 4) & (x < (3 * circle) / 4);
    }
    return unham(code);
}
namespace compact {
Packed encrypt(const Matrix& matrix, const std::array<Key, 2>& keys,
               const HeadOffset& head_offset, const TailOffsets& tail_offsets,
               const std::array<Label, 2>& labels) {
    return encrypt_row<true>(matrix,keys,head_offset,tail_offsets,labels);
}

Key keygen(const Matrix& matrix, Secret& secret) {
    RandomWords rng;
    auto ternary=[&] {
        const auto z=rng.uniform<11>();
        return (z==0)-(z==1);
    };
    std::array<Kernel,2> kernels;
    for (unsigned i=0;i<2;++i) for (unsigned k=0;k<degree;++k) {
        secret[i][k]=ternary();
        kernels[i].set(k,secret[i][k]);
    }
    Key result;
    for (unsigned i=0;i<3;++i) {
        std::array<std::int64_t,degree> product{};
        for (unsigned j=0;j<2;++j) accumulate(matrix[i][j],kernels[j],product);
        for (unsigned k=0;k<degree;++k) {
            const int x=(product[k]+ternary()) % int(q);
            result[i][k]=x+(x<0)*q;
        }
    }
    OPENSSL_cleanse(kernels.data(),sizeof(kernels));
    return result;
}

Label decrypt(const Secret& secret,unsigned branch,const HeadOffset& du,
              const TailOffsets& offsets,const Packed& ciphertext) {
    if (branch>=2) throw std::invalid_argument("invalid receiver choice");
    const auto bins=unpack(ciphertext);
    std::array<std::int64_t,length> head{},offset{};
    for (unsigned i=0;i<2;++i) {
        Kernel k;
        for (unsigned j=0;j<degree;++j) k.set(j,secret[i][j]);
        accumulate(bins.head[i],k,head);
        accumulate(du[i],k,offset);
        OPENSSL_cleanse(&k,sizeof(k));
    }
    Residues w;
    const unsigned mask=0u-branch;
    for (unsigned j=0;j<length;++j) {
        const int v=(bins.tail[0][j]&~mask)|(bins.tail[1][j]&mask);
        const int d=(offsets[0][j]&~mask)|(offsets[1][j]&mask);
        const auto x=std::int64_t(q)*(65*v-3*head[j])+scale*(offset[j]-d);
        const int r=x%circle;
        w[j]=r+(r<0)*circle;
    }
    return decode(w);
}
}
} // namespace qrom_ot::rows

namespace qrom_ot::rows::eight {
Key keygen(const Matrix& matrix,Secret& secret) {
    std::array<Byte,5*degree> tape;
    fill_random(tape);
    auto ternary=[&](unsigned i) {
        const unsigned x=tape[i]&31;
        return int(x>=29)-int(x<3);
    };
    std::array<Kernel,2> kernels;
    for (unsigned i=0;i<2;++i) for (unsigned j=0;j<degree;++j) {
        secret[i][j]=ternary(i*degree+j);
        kernels[i].set(j,secret[i][j]);
    }
    Key result;
    for (unsigned i=0;i<3;++i) {
        std::array<std::int64_t,degree> product{};
        for (unsigned j=0;j<2;++j) accumulate(matrix[i][j],kernels[j],product);
        for (unsigned k=0;k<degree;++k) {
            const int x=(product[k]+ternary((2+i)*degree+k))%int(q);
            result[i][k]=x+(x<0)*q;
        }
    }
    OPENSSL_cleanse(tape.data(),sizeof(tape));
    OPENSSL_cleanse(kernels.data(),sizeof(kernels));
    return result;
}

Row encrypt(const Matrix& matrix,const std::array<Key,8>& keys,const HeadOffset& du,
            const TailOffsets& shifts,std::array<Label,8>& seeds) {
    RandomWords rng;
    auto sample=[&] { const int x=rng.uniform<103>(); return x-rng.uniform<103>(); };
#ifdef QROM_OT_ROW_FFT
    std::array<fft::Spectrum,3> tape;
    for (auto& spectrum:tape) {
        fft::Noise y;
        for (auto& v:y) v=sample();
        spectrum=fft::transform_noise(y);
        OPENSSL_cleanse(y.data(),sizeof(y));
    }
#else
    std::array<Kernel,3> tape;
    for (auto& row:tape) for (unsigned j=0;j<degree;++j) row.set(j,sample());
#endif
    auto product=[&](std::array<const Poly*,3> factors,auto& out) {
#ifdef QROM_OT_ROW_FFT
        fft::dot(tape,factors,out);
#else
        for (unsigned j=0;j<3;++j) accumulate(*factors[j],tape[j],out);
#endif
    };
    HeadOffset bins;
    for (unsigned j=0;j<2;++j) {
        std::array<std::int64_t,degree> out{};
        product({&matrix[0][j],&matrix[1][j],&matrix[2][j]},out);
        for (unsigned k=0;k<degree;++k)
            bins[j][k]=quantize<154,q>(out[k]+du[j][k],rng);
    }
    Row row{pack_head(bins),{}};
    for (unsigned a=0;a<8;++a) {
        std::array<std::int64_t,length> out{};
        product({&keys[a][0],&keys[a][1],&keys[a][2]},out);
        // Low bits occupy positions 0..307 of the hint. The first
        // 272 high bits form the seed. Only the parity residual is sent.
        auto& hint=row.hints[a];
        auto& mu=seeds[a];
        mu.fill(0);
        for (unsigned k=0;k<272;++k) {
            const unsigned z=quantize<4,q>(out[k]+shifts[a][k],rng);
            hint[k/8]|=(z&1)<<(k%8);
            mu[k/8]|=(z>>1)<<(k%8);
        }
        const Code code=encode(mu);
        for (unsigned k=272;k<length;++k) {
            const unsigned z=quantize<4,q>(out[k]+shifts[a][k],rng);
            hint[k/8]|=(z&1)<<(k%8);
            hint[(k+36)/8]|=((z>>1)^code[k])<<((k+36)%8);
        }
    }
    OPENSSL_cleanse(tape.data(),sizeof(tape));
    return row;
}

Label decrypt(const Secret& secret,unsigned a,const HeadOffset& du,
              const TailOffsets& shifts,const Row& row) {
    if (a>=8) throw std::invalid_argument("invalid eight-way choice");
    const auto bins=unpack_head(row.head);
    std::array<std::int64_t,length> head{},offset{};
    for (unsigned i=0;i<2;++i) {
        Kernel k;
        for (unsigned j=0;j<degree;++j) k.set(j,secret[i][j]);
        accumulate(bins[i],k,head);
        accumulate(du[i],k,offset);
        OPENSSL_cleanse(&k,sizeof(k));
    }
    Residues w;
    auto hint=[&](unsigned i){return int((row.hints[a][i/8]>>(i%8))&1);};
    for (unsigned j=0;j<length;++j) {
        const auto r=2*std::int64_t(q)*head[j]+308*(shifts[a][j]-offset[j])
                    -77*int(q)*hint(j)+(j<272 ? 0 : (circle/2)*hint(j+36));
        const int v=r%circle;
        w[j]=v+(v<0)*circle;
    }
    return decode(w);
}
} // namespace qrom_ot::rows::eight
