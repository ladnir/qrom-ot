#include "rows.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <stdexcept>
#include <gmp.h>

namespace qrom_ot::rows {
namespace {

using Limb = mp_limb_t;
static_assert(GMP_NUMB_BITS == 64 && sizeof(Limb) == 8);
using Wide = unsigned __int128;
constexpr unsigned head_digits = 2 * degree;
constexpr unsigned tail_digits = 2 * code_bits;
constexpr unsigned tail_words = (3 * tail_digits + 63) / 64;
constexpr unsigned wire_words = (sizeof(Packed) + 7) / 8;
constexpr Limb radix4 = Limb{360} * 360 * 360 * 360;

mp_size_t used(const Limb* words, mp_size_t n) {
    while (n && words[n - 1] == 0) --n;
    return n;
}

struct Power {
    // 360^1024 occupies fewer than 9*1024 bits. Squaring can write a
    // leading zero limb even when the mathematical result is smaller.
    std::array<Limb, (9 * head_digits) / 64 + 2> words;
    mp_size_t size;
};

const auto& powers() {
    static const auto table = [] {
        std::array<Power, 8> p{};
        constexpr Wide radix8 = Wide{radix4} * radix4;
        p[0].words[0] = static_cast<Limb>(radix8);
        p[0].words[1] = static_cast<Limb>(radix8 >> 64);
        p[0].size = 2;
        for (unsigned i = 1; i < p.size(); ++i) {
            const auto& prev = p[i - 1];
            mpn_sqr(p[i].words.data(), prev.words.data(), prev.size);
            p[i].size = used(p[i].words.data(), 2 * prev.size);
        }
        return p;
    }();
    return table;
}

// Return high * p + low. The input limbs are normalized and low < p.
mp_size_t join(Limb* out, const Limb* low, mp_size_t nl, const Limb* high,
               mp_size_t nh, const Power& p) {
    if (!nh) {
        std::copy_n(low, nl, out);
        return nl;
    }
    if (nh <= p.size) mpn_mul(out, p.words.data(), p.size, high, nh);
    else mpn_mul(out, high, nh, p.words.data(), p.size);
    mp_size_t n = used(out, nh + p.size);
    if (nl && mpn_add(out, out, n, low, nl)) out[n++] = 1;
    return n;
}

void split(const Limb* in, mp_size_t n, const Power& p, Limb* low, Limb* high,
           mp_size_t& nl, mp_size_t& nh) {
    if (n < p.size) {
        std::copy_n(in, n, low);
        nl = n;
        nh = 0;
        return;
    }
    mpn_tdiv_qr(high, low, 0, in, n, p.words.data(), p.size);
    nl = used(low, p.size);
    nh = used(high, n - p.size + 1);
}

// Every level halves the number of base-360 digits. The extra two limbs
// accommodate the leading zeros written by GMP's multiply and divide APIs.
template<unsigned N>
using HeadWords = std::array<Limb, (9 * N + 63) / 64 + 2>;

Limb pack_four(const std::uint16_t* d) {
    if (d[0] >= 360 || d[1] >= 360 || d[2] >= 360 || d[3] >= 360)
        throw std::invalid_argument("invalid head bin");
    return d[0] + 360 * (Limb(d[1]) + 360 * (Limb(d[2]) + 360 * Limb(d[3])));
}

template<unsigned N>
mp_size_t pack_head(Limb* out, const Bins& bins, unsigned start) {
    if constexpr (N == 8) {
        const auto* d = &bins.head[start / degree][start % degree];
        const Wide w = Wide{pack_four(d + 4)} * radix4 + pack_four(d);
        out[0] = static_cast<Limb>(w);
        out[1] = static_cast<Limb>(w >> 64);
        return used(out, 2);
    } else {
        HeadWords<N / 2> low, high;
        auto nl = pack_head<N / 2>(low.data(), bins, start);
        auto nh = pack_head<N / 2>(high.data(), bins, start + N / 2);
        return join(out, low.data(), nl, high.data(), nh, powers()[std::countr_zero(N / 16)]);
    }
}

void unpack_four(Limb w, std::uint16_t* d) {
    for (unsigned j = 0; j < 3; ++j) {
        d[j] = w % 360;
        w /= 360;
    }
    d[3] = static_cast<std::uint16_t>(w);
}

template<unsigned N>
void unpack_head(const Limb* in, mp_size_t n, Bins& bins, unsigned start) {
    if constexpr (N == 8) {
        Wide w = n ? in[0] : 0;
        if (n == 2) w |= Wide{in[1]} << 64;
        auto* d = &bins.head[start / degree][start % degree];
        const Limb high = static_cast<Limb>(w / radix4);
        unpack_four(static_cast<Limb>(w - Wide{high} * radix4), d);
        unpack_four(high, d + 4);
    } else {
        HeadWords<N / 2> low, high;
        mp_size_t nl, nh;
        split(in, n, powers()[std::countr_zero(N / 16)], low.data(), high.data(), nl, nh);
        unpack_head<N / 2>(low.data(), nl, bins, start);
        unpack_head<N / 2>(high.data(), nh, bins, start + N / 2);
    }
}

} // namespace

Packed pack(const Bins& bins) {
    std::array<Limb, tail_words + 1> tail{};
    for (unsigned i = 0; i < tail_digits; ++i) {
        const Limb v = bins.tail[i / code_bits][i % code_bits];
        if (v >= 8) throw std::invalid_argument("invalid tail bin");
        const unsigned pos = 3 * i, shift = pos % 64;
        tail[pos / 64] |= v << shift;
        if (shift > 61) tail[pos / 64 + 1] |= v >> (64 - shift);
    }
    HeadWords<head_digits> head;
    const auto nh = pack_head<head_digits>(head.data(), bins, 0);
    std::array<Limb, wire_words + 2> words{};
    join(words.data(), head.data(), nh, tail.data(), used(tail.data(), tail_words), powers().back());
    Packed out;
    if constexpr (std::endian::native == std::endian::little)
        std::memcpy(out.data(), words.data(), out.size());
    else for (unsigned i = 0; i < out.size(); ++i)
        out[i] = static_cast<std::uint8_t>(words[i / 8] >> (8 * (i % 8)));
    return out;
}

bool is_canonical(const Packed& ciphertext) {
    static const Packed maximum = [] {
        Bins bins;
        for (auto& v : bins.head) v.fill(359);
        for (auto& v : bins.tail) v.fill(7);
        return pack(bins);
    }();
    return !std::lexicographical_compare(maximum.rbegin(), maximum.rend(),
                                         ciphertext.rbegin(), ciphertext.rend());
}

Bins unpack(const Packed& ciphertext) {
    if (!is_canonical(ciphertext)) throw std::invalid_argument("noncanonical row");
    std::array<Limb, wire_words> words{};
    if constexpr (std::endian::native == std::endian::little)
        std::memcpy(words.data(), ciphertext.data(), ciphertext.size());
    else for (unsigned i = 0; i < ciphertext.size(); ++i)
        words[i / 8] |= Limb(ciphertext[i]) << (8 * (i % 8));
    HeadWords<head_digits> head;
    std::array<Limb, tail_words + 2> tail{};
    mp_size_t nh, nt;
    split(words.data(), used(words.data(), wire_words), powers().back(),
          head.data(), tail.data(), nh, nt);
    Bins bins;
    unpack_head<head_digits>(head.data(), nh, bins, 0);
    for (unsigned i = 0; i < tail_digits; ++i) {
        const unsigned pos = 3 * i, shift = pos % 64;
        Limb digit = tail[pos / 64] >> shift;
        if (shift > 61) digit |= tail[pos / 64 + 1] << (64 - shift);
        bins.tail[i / code_bits][i % code_bits] = digit & 7;
    }
    return bins;
}
} // namespace qrom_ot::rows
