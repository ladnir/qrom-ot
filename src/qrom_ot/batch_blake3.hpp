#pragma once
#include <blake3.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <span>

namespace qrom_ot::batch::b3 {
using u8 = std::uint8_t;
using u32 = std::uint32_t;

#if defined(__AVX2__) && (defined(__GNUC__) || defined(__clang__))
#define QROM_OT_B3_X8 1
// Eight independent BLAKE3 compressions in structure-of-arrays layout.
using Vec = u32 __attribute__((vector_size(32)));
inline Vec splat(u32 x) { return Vec{} + x; }
template<unsigned n> inline Vec rotr(Vec x) { return (x >> n) | (x << (32-n)); }
inline void mix(Vec& a, Vec& b, Vec& c, Vec& d, Vec x, Vec y) {
    a += b+x; d=rotr<16>(d^a); c+=d; b=rotr<12>(b^c);
    a += b+y; d=rotr<8>(d^a);  c+=d; b=rotr<7>(b^c);
}
constexpr std::array<unsigned,16> order(unsigned round) {
    constexpr unsigned perm[]{2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
    std::array<unsigned,16> a{};
    for (unsigned i=0;i<16;++i) a[i]=i;
    while (round--) {
        auto prev=a;
        for (unsigned i=0;i<16;++i) a[i]=prev[perm[i]];
    }
    return a;
}
template<unsigned r> inline void round(Vec* v, const Vec* m) {
    constexpr auto p=order(r);
    mix(v[0],v[4],v[8],v[12],m[p[0]],m[p[1]]);
    mix(v[1],v[5],v[9],v[13],m[p[2]],m[p[3]]);
    mix(v[2],v[6],v[10],v[14],m[p[4]],m[p[5]]);
    mix(v[3],v[7],v[11],v[15],m[p[6]],m[p[7]]);
    mix(v[0],v[5],v[10],v[15],m[p[8]],m[p[9]]);
    mix(v[1],v[6],v[11],v[12],m[p[10]],m[p[11]]);
    mix(v[2],v[7],v[8],v[13],m[p[12]],m[p[13]]);
    mix(v[3],v[4],v[9],v[14],m[p[14]],m[p[15]]);
}
template<bool wide> inline void compress(Vec* cv,const Vec* m,Vec counter,unsigned len,unsigned flags,Vec* out) {
    Vec v[16];
    std::copy_n(cv,8,v);
    v[8]=splat(0x6a09e667); v[9]=splat(0xbb67ae85);
    v[10]=splat(0x3c6ef372); v[11]=splat(0xa54ff53a);
    v[12]=counter; v[13]=Vec{}; v[14]=splat(len); v[15]=splat(flags);
    round<0>(v,m); round<1>(v,m); round<2>(v,m); round<3>(v,m);
    round<4>(v,m); round<5>(v,m); round<6>(v,m);
    if constexpr (wide) for (unsigned i=0;i<8;++i) out[8+i]=v[8+i]^cv[i];
    for (unsigned i=0;i<8;++i) out[i]=v[i]^v[8+i];
}
inline u32 load(const u8* p) { u32 w; std::memcpy(&w,p,4); return w; }
constexpr unsigned start=1, end=2, root=8;

// The short public-matrix and branch addresses have a single root chunk.
// Squeeze eight consecutive output blocks per compression.
inline void finish(const blake3_hasher& h,std::span<u8> out) {
    const auto& c=h.chunk;
    size_t offset=0;
    if (out.size()>=512 && !h.cv_stack_len && !c.chunk_counter) {
        Vec cv[8],m[16],words[16];
        for (unsigned i=0;i<8;++i) cv[i]=splat(c.cv[i]);
        for (unsigned i=0;i<16;++i) m[i]=splat(load(c.buf+4*i));
        for (;offset+512<=out.size();offset+=512) {
            compress<true>(cv,m,splat(offset/64)+Vec{0,1,2,3,4,5,6,7},
                           c.buf_len,root|end|(c.blocks_compressed?0:start),words);
            for (unsigned l=0;l<8;++l) for (unsigned i=0;i<16;++i) {
                u32 word=words[i][l]; std::memcpy(out.data()+offset+64*l+4*i,&word,4);
            }
        }
    }
    if (offset<out.size()) blake3_hasher_finalize_seek(&h,offset,out.data()+offset,out.size()-offset);
}

// Shared single-chunk prefix followed by LE16(index), branch and 34-byte label.
// Unused lanes in the last SIMD group are discarded.
template<size_t bytes,class InputAt,class Consume>
void labels(const blake3_hasher& prefix,unsigned count,InputAt input,Consume consume) {
    const auto& c=prefix.chunk;
    constexpr unsigned suffix=37;
    const unsigned len=c.buf_len+suffix;
    alignas(32) u8 data[8][128]{};
    for (auto& lane:data) std::memcpy(lane,c.buf,c.buf_len);
    for (unsigned first=0; first<count; first+=8) {
        const unsigned lanes=std::min(8u,count-first);
        for (unsigned l=0;l<lanes;++l) input(first+l,data[l]+c.buf_len);
        Vec cv[8],m[16];
        for (unsigned i=0;i<8;++i) cv[i]=splat(c.cv[i]);
        for (unsigned pos=0;pos<len;pos+=64) {
            for (unsigned i=0;i<16;++i) for (unsigned l=0;l<8;++l)
                m[i][l]=load(data[l]+pos+4*i);
            const unsigned block=std::min(64u,len-pos);
            compress<false>(cv,m,Vec{},block,(!pos && !c.blocks_compressed ? start : 0) |
                            (pos+block==len ? end|root : 0),cv);
        }
        for (unsigned l=0;l<lanes;++l) {
            std::array<u8,bytes> result;
            for (unsigned i=0;i<bytes;++i) result[i]=u8(cv[i/4][l]>>(8*(i%4)));
            consume(first+l,result);
        }
    }
}
#else
inline void finish(const blake3_hasher& h,std::span<u8> out) {
    blake3_hasher_finalize(&h,out.data(),out.size());
}
#endif
} // namespace qrom_ot::batch::b3
