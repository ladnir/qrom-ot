#include "../rows.hpp"
#include "../sender_fft.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cfenv>
#include <iostream>
#include <memory>
#include <random>
#include <stdexcept>

#include <openssl/bn.h>

namespace {
using namespace qrom_ot::rows;

void require(bool condition, const char* why) {
    if (!condition) throw std::runtime_error(why);
}

template<class F>
void require_invalid(F f) {
    try { f(); }
    catch (const std::invalid_argument&) { return; }
    throw std::runtime_error("expected invalid_argument");
}

Packed reference_pack(const Bins& bins) {
    std::unique_ptr<BIGNUM, decltype(&BN_free)> n(BN_new(), BN_free);
    require(n != nullptr, "BIGNUM allocation failure");
    for (int branch = 1; branch >= 0; --branch)
        for (auto it = bins.tail[branch].rbegin(); it != bins.tail[branch].rend(); ++it)
            require(BN_mul_word(n.get(), 8) && BN_add_word(n.get(), *it), "BN tail packing failed");
    for (int j = 1; j >= 0; --j)
        for (auto it = bins.head[j].rbegin(); it != bins.head[j].rend(); ++it)
            require(BN_mul_word(n.get(), 360) && BN_add_word(n.get(), *it), "BN head packing failed");
    Packed output;
    require(BN_bn2lebinpad(n.get(), output.data(), output.size()) == int(output.size()), "BN length");
    return output;
}

void test_codec(std::mt19937& gen) {
    Bins bins;
    for (auto& poly : bins.head)
        for (auto& v : poly) v = gen() % 360;
    for (auto& tail : bins.tail)
        for (auto& v : tail) v = gen() % 8;
    const auto packed = pack(bins);
    require(packed == reference_pack(bins), "mixed-radix differential");
    auto decoded = unpack(packed);
    require(decoded.head == bins.head && decoded.tail == bins.tail, "codec round trip");
    for (auto& row : bins.head) row.fill(359);
    for (auto& row : bins.tail) row.fill(7);
    Packed max = reference_pack(bins);
    require(is_canonical(max) && max == pack(bins), "maximum not accepted");
    for (auto& v : max) if (++v) break;
    require(!is_canonical(max), "first noncanonical value accepted");
    require_invalid([&] { (void)unpack(max); });
    bins.tail[1].back() = 8;
    require_invalid([&] { (void)pack(bins); });
    bins.tail[1].back() = 7;
    bins.head[0].back() = 360;
    require_invalid([&] { (void)pack(bins); });
}

void test_sparse_codec() {
    Bins bins{};
    auto check = [&] {
        const auto expected = reference_pack(bins);
        require(pack(bins) == expected, "sparse mixed-radix encoding");
        const Bins parsed = unpack(expected);
        require(parsed.head == bins.head && parsed.tail == bins.tail, "sparse mixed-radix decoding");
    };
    check();
    // Exercise empty subtrees, both sides of each split, and a zero head
    // followed by a nonzero tail whose octal digit crosses a limb boundary.
    for (unsigned split = 8; split <= 512; split *= 2) {
        for (unsigned i : {split - 1, split}) {
            bins.head[i / degree][i % degree] = 359;
            check();
            bins.head[i / degree][i % degree] = 0;
        }
    }
    for (unsigned i : {0u, 21u, 42u, 561u}) {
        bins.tail[i / code_bits][i % code_bits] = 7;
        check();
        bins.tail[i / code_bits][i % code_bits] = 0;
    }
}

int signed_index(std::size_t k, std::size_t j) { return k >= j ? 1 : -1; }

void test_keygen(const Matrix& m, const Secret& s, const Key& key) {
    for (std::size_t row = 0; row < 3; ++row) {
        for (std::size_t k = 0; k < degree; ++k) {
            std::int64_t product = 0;
            for (std::size_t col = 0; col < 2; ++col)
                for (std::size_t j = 0; j < degree; ++j)
                    product += signed_index(k, j) * int(m[row][col][j]) * s[col][(degree + k - j) % degree];
            const auto err = ((key[row][k] - product) % modulus + modulus) % modulus;
            require(err == 0 || err == 1 || err == modulus - 1, "key equation failed");
        }
    }
}

Label reference_decrypt(const Secret& secret, unsigned branch, const HeadOffset& d,
                        const TailOffsets& offset, const Bins& bins) {
    constexpr std::int64_t circle = 360 * modulus;
    std::array<bool, code_bits + 1> code{};
    unsigned syndrome = 0;
    for (std::size_t k = 0; k < code_bits; ++k) {
        std::int64_t w = 45LL * modulus * bins.tail[branch][k] - 360LL * offset[branch][k];
        for (std::size_t j = 0; j < degree; ++j) {
            for (std::size_t c = 0; c < 2; ++c) {
                const auto head = std::int64_t(modulus) * bins.head[c][j] - 360LL * d[c][j];
                w -= signed_index(k, j) * secret[c][(degree + k - j) % degree] * head;
            }
        }
        w = (w % circle + circle) % circle;
        code[k + 1] = std::min(w, circle - w) > std::abs(w - circle / 2);
        if (code[k + 1]) syndrome ^= k + 1;
    }
    if (syndrome <= code_bits) code[syndrome] = !code[syndrome];
    Label output{};
    unsigned j = 0;
    for (std::size_t k = 1; k <= code_bits; ++k) {
        if ((k & (k - 1)) == 0) continue;
        output[j / 8] |= unsigned(code[k]) << (j % 8);
        ++j;
    }
    return output;
}

void test_rows(std::mt19937& gen) {
    Matrix m;
    HeadOffset head;
    TailOffsets tail;
    for (auto& row : m) for (auto& p : row) for (auto& x : p) x = gen() % modulus;
    for (auto& p : head) for (auto& x : p) x = gen() % modulus;
    for (auto& off : tail) for (auto& x : off) x = gen() % modulus;
    std::array<Secret, 2> secrets;
    std::array<Key, 2> keys;
    for (unsigned b = 0; b < 2; ++b) {
        keys[b] = keygen(m, secrets[b]);
        test_keygen(m, secrets[b], keys[b]);
    }
    std::array<Label,2> labels;
    for (auto& l : labels) for (auto& v : l) v = gen();
    const auto ct = encrypt(m, keys, head, tail, labels);
    Bins bins = unpack(ct);
    for (unsigned b = 0; b < 2; ++b) {
        require(decrypt(secrets[b], b, head, tail, ct) == labels[b], "honest decryption");
        require(reference_decrypt(secrets[b], b, head, tail, bins) == labels[b], "reference decryption");
    }

    // Arbitrary well-formed ciphertexts must have a total, deterministic decoder.
    for (auto& p : bins.head) for (auto& x : p) x = gen() % 360;
    for (auto& off : bins.tail) for (auto& x : off) x = gen() % 8;
    for (unsigned b = 0; b < 2; ++b)
        require(reference_decrypt(secrets[b], b, head, tail, bins) ==
                decrypt(secrets[b], b, head, tail, pack(bins)), "malformed plaintext agreement");
    require_invalid([&] { (void)decrypt(secrets[0], 2, head, tail, ct); });
}

#ifdef QROM_OT_ROW_FFT
void test_sender_products(std::mt19937& gen) {
    const int saved_rounding = std::fegetround();
    for (int mode : {FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO, FE_TONEAREST}) {
        require(std::fesetround(mode) == 0, "cannot select rounding mode");
        for (unsigned sample = 0; sample < 7; ++sample) {
            std::array<Poly,3> polys;
            std::array<fft::Noise,3> noise;
            std::array<fft::Spectrum,3> spectra;
            for (unsigned t = 0; t < 3; ++t) {
                for (unsigned j = 0; j < degree; ++j) {
                    int f = int(gen() % modulus) - modulus/2;
                    int e = int(gen() % 133) - 66;
                    if (sample <= 1) { f = modulus/2; e = sample ? -66 : 66; }
                    if (sample == 2) { f = (j & 1) ? -32718 : 32718; e = (j & 1) ? 66 : -66; }
                    if (sample == 3) { f = j == degree-1 ? -32718 : 0; e = j == 1 ? 66 : 0; }
                    polys[t][j] = f < 0 ? f + modulus : f;
                    noise[t][j] = static_cast<std::int16_t>(e);
                }
                spectra[t] = fft::transform_noise(noise[t]);
            }
            std::array<std::int64_t,degree> expected{}, full;
            for (unsigned t = 0; t < 3; ++t) for (unsigned i = 0; i < degree; ++i) {
                int f = polys[t][i];
                if (f > modulus/2) f -= modulus;
                for (unsigned j = 0; j < degree; ++j) {
                    const auto k = i+j;
                    expected[k % degree] += (k >= degree ? -f : f) * noise[t][j];
                }
            }
            const std::array<const Poly*,3> factors{&polys[0],&polys[1],&polys[2]};
            fft::dot(spectra,factors,full);
            require(full == expected, "full sender product differs from integer convolution");
            std::array<std::int64_t,code_bits> prefix;
            fft::dot(spectra,factors,prefix);
            require(std::equal(prefix.begin(),prefix.end(),expected.begin()), "tail sender product differs");
        }
    }
    require(std::fesetround(saved_rounding) == 0, "cannot restore rounding mode");
}
#endif

void test_hamming_boundaries() {
    // Encode without noise. At D=0, q odd makes quantize(0) exactly zero for every jitter.
    std::array<Label,2> labels{};
    labels[0].fill(0x9b);
    labels[1].fill(0xe1);
    const Packed clean = encrypt({}, {}, {}, {}, labels);
    const Bins bins = unpack(clean);
    for (unsigned pos : {1u, 3u, 255u, 256u, 281u}) {
        auto changed = bins;
        for (unsigned b=0; b<2; ++b) changed.tail[b][pos - 1] ^= 4;
        const auto corrupted = pack(changed);
        for (unsigned b=0; b<2; ++b)
            require(decrypt({}, b, {}, {}, corrupted) == labels[b], "single-bit error correction");
    }
    Bins tie{};
    for (auto& tail : tie.tail) tail.fill(2);
    require(decrypt({}, 0, {}, {}, pack(tie)) == Label{}, "tie toward zero (+q/4)");
    for (auto& tail : tie.tail) tail.fill(6);
    require(decrypt({}, 1, {}, {}, pack(tie)) == Label{}, "tie toward zero (-q/4)");
}
} // namespace

int main() {
    std::mt19937 gen(0x284371);
#ifdef QROM_OT_ROW_FFT
    test_sender_products(gen);
#endif
    test_codec(gen);
    test_sparse_codec();
    test_hamming_boundaries();
    for (unsigned i=0; i<4; ++i) test_rows(gen);
    std::cout << "batch row tests passed\n";
}
