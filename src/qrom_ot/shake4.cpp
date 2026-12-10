#include "shake4.hpp"

#if defined(__AVX2__)
#include <algorithm>
#include <cstring>
#include <utility>
#include <immintrin.h>

namespace qrom_ot::detail {
namespace {
using Byte = std::uint8_t;
using V = __m256i;
using In = std::array<const Byte*,4>;
using Out = std::array<Byte*,4>;
constexpr unsigned rate = 136;
constexpr unsigned rotation[25] = {0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39,
                                    41,45,15,21,8, 18,2,61,56,14};
constexpr std::uint64_t rc[] = {
    0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,
    0x000000000000808b,0x0000000080000001,0x8000000080008081,0x8000000000008009,
    0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
    0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
    0x8000000000008002,0x8000000000000080,0x000000000000800a,0x800000008000000a,
    0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008
};

template<unsigned R> V rot(V v) {
    if constexpr (R == 0) return v;
    else return _mm256_or_si256(_mm256_slli_epi64(v,R),_mm256_srli_epi64(v,64-R));
}

template<std::size_t... I>
void permute(V (&a)[25], std::index_sequence<I...>) {
    for (const auto constant : rc) {
        V c[5], d[5], b[25];
        for (unsigned x=0; x<5; ++x) c[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x=0; x<5; ++x) d[x] = c[(x+4)%5] ^ rot<1>(c[(x+1)%5]);
        // Keccak-f[1600]. Each SIMD lane follows one independent state.
        ((b[I/5 + 5*((2*(I%5) + 3*(I/5))%5)] = rot<rotation[I]>(a[I]^d[I%5])), ...);
        ((a[I] = b[I] ^ _mm256_andnot_si256(b[I/5*5+(I+1)%5], b[I/5*5+(I+2)%5])), ...);
        a[0] ^= _mm256_set1_epi64x(static_cast<long long>(constant));
    }
}

void transpose(V a, V b, V c, V d, V (&v)[4]) {
    const V ab0 = _mm256_unpacklo_epi64(a,b), ab1 = _mm256_unpackhi_epi64(a,b);
    const V cd0 = _mm256_unpacklo_epi64(c,d), cd1 = _mm256_unpackhi_epi64(c,d);
    v[0] = _mm256_permute2x128_si256(ab0,cd0,0x20);
    v[1] = _mm256_permute2x128_si256(ab1,cd1,0x20);
    v[2] = _mm256_permute2x128_si256(ab0,cd0,0x31);
    v[3] = _mm256_permute2x128_si256(ab1,cd1,0x31);
}

void absorb(V (&a)[25], const In& in) {
    for (unsigned j=0; j<16; j+=4) {
        auto load = [&](unsigned k) { return _mm256_loadu_si256(reinterpret_cast<const V*>(in[k]+8*j)); };
        V words[4];
        transpose(load(0),load(1),load(2),load(3),words);
        for (unsigned k=0; k<4; ++k) a[j+k] ^= words[k];
    }
    long long last[4];
    for (unsigned k=0; k<4; ++k) std::memcpy(&last[k],in[k]+128,8);
    a[16] ^= _mm256_set_epi64x(last[3],last[2],last[1],last[0]);
    permute(a,std::make_index_sequence<25>{});
}

void extract(const V (&a)[25], const Out& out, std::size_t n) {
    unsigned j=0;
    for (; 8*j+32 <= n; j+=4) {
        V words[4];
        transpose(a[j],a[j+1],a[j+2],a[j+3],words);
        for (unsigned k=0; k<4; ++k)
            _mm256_storeu_si256(reinterpret_cast<V*>(out[k]+8*j),words[k]);
    }
    for (; 8*j<n; ++j) {
        std::uint64_t words[4];
        _mm256_storeu_si256(reinterpret_cast<V*>(words),a[j]);
        for (unsigned k=0; k<4; ++k) std::memcpy(out[k]+8*j,&words[k],std::min<std::size_t>(n-8*j,8));
    }
}
}

void shake256x4(In in, std::size_t in_bytes, Out out, std::size_t out_bytes) {
    V a[25]{};
    while (in_bytes >= rate) {
        absorb(a,in);
        for (auto& p : in) p += rate;
        in_bytes -= rate;
    }
    Byte last[4][rate]{};
    for (unsigned k=0; k<4; ++k) {
        if (in_bytes) std::memcpy(last[k],in[k],in_bytes);
        last[k][in_bytes] = 0x1f;
        last[k][rate-1] ^= 0x80;
        in[k] = last[k];
    }
    absorb(a,in);
    while (out_bytes > rate) {
        extract(a,out,rate);
        for (auto& p : out) p += rate;
        out_bytes -= rate;
        permute(a,std::make_index_sequence<25>{});
    }
    extract(a,out,out_bytes);
}
}
#endif
