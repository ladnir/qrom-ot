// Standalone benchmark of Cui et al., AESOP, Fig. 6 and Sec. 7.1.
// Honest execution only. Not a network protocol or a production implementation.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <immintrin.h>
#include <openssl/rand.h>
#include <blake3.h>
extern "C" {
#include "indcpa.h"
#include "rejsample.h"
}

namespace {
using Byte = std::uint8_t;
template<size_t N> using Bytes = std::array<Byte,N>;
using Word = Bytes<32>;
using Offset = Bytes<768>;
using Ciphertext = Bytes<672>;
static_assert(KYBER_K == 2 && KYBER_Q == 3329 && KYBER_POLYVECBYTES == 768);

void check(bool ok) {
    if (!ok) throw std::runtime_error("AESOP benchmark check failed");
}
template<class T> void randomize(T& obj) {
    check(RAND_bytes(reinterpret_cast<Byte*>(&obj), sizeof(obj)) == 1);
}

// Rijndael with Nb = Nk = 8. Before each AES round, permute the two
// halves so that the two local ShiftRows give offsets (0,1,3,4) mod 8.
using V = __m256i;
inline V load(const Word& x) { return _mm256_loadu_si256((const V*)x.data()); }
inline Word store(V v) {
    Word x;
    _mm256_storeu_si256((V*)x.data(), v);
    return x;
}
template<int dir> inline V adjust(V x) {
    constexpr auto mask = [] {
        Word m{};
        constexpr int shifts[]{0,1,3,4};
        for(int i=0; i<32; ++i) {
            int r=i%4, c=(i/4-dir*r+4)%4;
            int src=(c+dir*shifts[r]+8)%8;
            m[i]=(src%4)*4+r+(src>=4 ? 128 : 0);
        }
        return m;
    }();
    V m=load(mask), other=_mm256_permute2x128_si256(x,x,1);
    return _mm256_blendv_epi8(_mm256_shuffle_epi8(x,m),
                              _mm256_shuffle_epi8(other,_mm256_xor_si256(m,_mm256_set1_epi8(-128))),m);
}
inline __m128i prefix(__m128i x) {
    x=_mm_xor_si128(x,_mm_slli_si128(x,4));
    return _mm_xor_si128(x,_mm_slli_si128(x,8));
}
template<bool inverse> Word rijndael(const Word& key, const Word& block) {
    V keys[15];
    keys[0]=load(key);
    __m128i lo=_mm256_castsi256_si128(keys[0]), hi=_mm256_extracti128_si256(keys[0],1);
    constexpr int rc[]{1,2,4,8,16,32,64,128,27,54,108,216,171,77};
    for(int i=0;i<14;++i) {
        auto t=_mm_shuffle_epi32(hi,255);
        t=_mm_shuffle_epi8(t,_mm_setr_epi8(1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0));
        lo=_mm_xor_si128(prefix(lo),_mm_aesenclast_si128(t,_mm_set1_epi32(rc[i])));
        hi=_mm_xor_si128(prefix(hi),_mm_aesenclast_si128(_mm_shuffle_epi32(lo,255),_mm_setzero_si128()));
        keys[i+1]=_mm256_set_m128i(hi,lo);
    }
    V v=_mm256_xor_si256(load(block),keys[inverse?14:0]);
    if constexpr(inverse) {
        for(int i=13;i>0;--i) {
            V k=_mm256_set_m128i(_mm_aesimc_si128(_mm256_extracti128_si256(keys[i],1)),
                                 _mm_aesimc_si128(_mm256_castsi256_si128(keys[i])));
            v=_mm256_aesdec_epi128(adjust<-1>(v),k);
        }
        return store(_mm256_aesdeclast_epi128(adjust<-1>(v),keys[0]));
    } else {
        for(int i=1;i<14;++i) v=_mm256_aesenc_epi128(adjust<1>(v),keys[i]);
        return store(_mm256_aesenclast_epi128(adjust<1>(v),keys[14]));
    }
}

struct Address {
    Word sid;
    Byte groups, index, branch;
    template<size_t N> blake3_hasher hash(Byte purpose, const Bytes<N>& input) const {
        static_assert(sizeof(Address)==35);
        blake3_hasher h;
        blake3_hasher_init(&h);
        blake3_hasher_update(&h,&purpose,1);
        blake3_hasher_update(&h,this,sizeof(*this));
        blake3_hasher_update(&h,input.data(),N);
        return h;
    }
    Word key(const Offset& r) const {
        auto h=hash(0,r);
        Word k;
        blake3_hasher_finalize(&h,k.data(),32);
        return k;
    }
    Word expand(const Word& c, polyvec& shift) const {
        auto h=hash(1,c);
        constexpr size_t len=REJ_UNIFORM_AVX_BUFLEN;
        Bytes<32+2*len> out;
        blake3_hasher_finalize(&h,out.data(),out.size());
        // Uniform coefficients in the AVX2 library's internal NTT order.
        for(size_t j=0;j<2;++j) {
            auto dst=shift.vec[j].coeffs;
            unsigned n=rej_uniform_avx(dst,out.data()+32+j*len);
            for(size_t pos=out.size()+j*len;n<256;pos+=2*len) {
                alignas(32) int16_t extra[256];
                Bytes<len> buf;
                blake3_hasher_finalize_seek(&h,pos,buf.data(),len);
                unsigned count=rej_uniform_avx(extra,buf.data());
                unsigned take=std::min(count,256-n);
                std::copy_n(extra,take,dst+n);
                n+=take;
            }
        }
        Word rho;
        std::copy_n(out.begin(),32,rho.begin());
        return rho;
    }
};

// K-PKE with an externally supplied matrix seed and (du,dv)=(9,3).
// Each group of eight compressed coefficients occupies exactly D bytes.
template<unsigned D> void compress(Byte* out, const poly& p) {
    for(unsigned i=0;i<256;i+=8,out+=D) {
        uint32_t a[8];
        for(unsigned j=0;j<8;++j) {
            int x=p.coeffs[i+j];
            x+=x<0?3329:0;
            a[j]=(((unsigned(x)<<D)+1664)/3329)&((1u<<D)-1);
        }
        uint64_t bits=0;
        for(unsigned j=0;j<7;++j) bits|=uint64_t(a[j])<<(j*D);
        bits|=uint64_t(a[7])<<(7*D);
        std::memcpy(out,&bits,std::min(D,8u));
        if constexpr(D==9) out[8]=a[7]>>1;
    }
}
template<unsigned D> void decompress(poly& p,const Byte* in) {
    for(unsigned i=0;i<256;i+=8,in+=D) {
        uint64_t bits=0;
        std::memcpy(&bits,in,std::min(D,8u));
        for(unsigned j=0;j<8;++j) {
            unsigned a=(bits>>(j*D))&((1u<<D)-1);
            if constexpr(D==9) if(j==7) a|=unsigned(in[8])<<1;
            p.coeffs[i+j]=(a*3329+(1u<<(D-1)))>>D;
        }
    }
}
void makeOffset(Offset& r,polyvec& sk,const polyvec& shift,const Word& rho,const Word& noise) {
    polyvec mat[2],e,t;
    gen_matrix(mat,rho.data(),0);
    poly_getnoise_eta1_4x(&sk.vec[0],&sk.vec[1],&e.vec[0],&e.vec[1],noise.data(),0,1,2,3);
    polyvec_ntt(&sk);
    polyvec_reduce(&sk);
    polyvec_ntt(&e);
    for(int i=0;i<2;++i) {
        auto p=&t.vec[i];
        polyvec_basemul_acc_montgomery(p,&mat[i],&sk);
        poly_tomont(p);
        poly_add(p,p,&e.vec[i]);
        poly_sub(p,p,&shift.vec[i]);
    }
    polyvec_reduce(&t);
    polyvec_tobytes(r.data(),&t);
}
void encrypt(Ciphertext& ct,const polyvec& pk,const Word& rho,const Word& msg,const Word& coins) {
    polyvec mat[2],y,e,u;
    poly v,err,m;
    gen_matrix(mat,rho.data(),1);
    poly_getnoise_eta1122_4x(&y.vec[0],&y.vec[1],&e.vec[0],&e.vec[1],coins.data(),0,1,2,3);
    poly_getnoise_eta2(&err,coins.data(),4);
    polyvec_ntt(&y);
    for(int i=0;i<2;++i) polyvec_basemul_acc_montgomery(&u.vec[i],&mat[i],&y);
    polyvec_basemul_acc_montgomery(&v,&pk,&y);
    polyvec_invntt_tomont(&u);
    poly_invntt_tomont(&v);
    polyvec_add(&u,&u,&e);
    polyvec_reduce(&u);
    poly_frommsg(&m,msg.data());
    poly_add(&v,&v,&err);
    poly_add(&v,&v,&m);
    poly_reduce(&v);
    compress<9>(ct.data(),u.vec[0]);
    compress<9>(ct.data()+288,u.vec[1]);
    compress<3>(ct.data()+576,v);
}
Word decrypt(const Ciphertext& ct,const polyvec& sk) {
    polyvec u;
    poly v,p;
    decompress<9>(u.vec[0],ct.data());
    decompress<9>(u.vec[1],ct.data()+288);
    decompress<3>(v,ct.data()+576);
    polyvec_ntt(&u);
    polyvec_basemul_acc_montgomery(&p,&sk,&u);
    poly_invntt_tomont(&p);
    poly_sub(&v,&v,&p);
    poly_reduce(&v);
    Word m;
    poly_tomsg(m.data(),&v);
    return m;
}

struct Request { Offset r; Word z; };
using Reply = std::array<Ciphertext,4>;
static_assert(sizeof(Request)==800 && sizeof(Reply)==2688);
using Clock = std::chrono::steady_clock;

template<Byte M> void trial(int id) {
    std::array<std::array<Word,4>,M> table;
    Bytes<M> choice;
    Word sid;
    randomize(sid);
    randomize(choice);
    // Two independent pairs of 128-bit strings per honest table.
    for(auto& row:table) {
        randomize(row[0]);
        randomize(row[3]);
        for(int j:{1,2}) {
            std::memcpy(row[j].data(),row[j&1?3:0].data(),16);
            std::memcpy(row[j].data()+16,row[j&2?3:0].data()+16,16);
        }
    }
    for(auto& a:choice) a&=3;
    std::array<polyvec,M> secrets;
    std::array<Request,M> first;
    std::array<Reply,M> second;
    std::array<Word,M> result;
    const auto t0=Clock::now();
    std::array<std::array<Word,2>,M> opening;
    randomize(opening);
    for(Byte i=0;i<M;++i) {
        auto& [r,z]=first[i];
        const auto& [c,noise]=opening[i];
        Address addr{sid,M,i,choice[i]};
        polyvec shift;
        Word rho=addr.expand(c,shift);
        makeOffset(r,secrets[i],shift,rho,noise);
        z=rijndael<false>(addr.key(r),c);
    }
    const auto t1=Clock::now();
    std::array<std::array<Word,4>,M> coins;
    randomize(coins);
    for(Byte i=0;i<M;++i) {
        const auto& [r,z]=first[i];
        polyvec offset;
        polyvec_frombytes(&offset,r.data());
        for(Byte a=0;a<4;++a) {
            Address addr{sid,M,i,a};
            Word c=rijndael<true>(addr.key(r),z);
            polyvec pk;
            Word rho=addr.expand(c,pk);
            polyvec_add(&pk,&pk,&offset);
            polyvec_reduce(&pk);
            encrypt(second[i][a],pk,rho,table[i][a],coins[i][a]);
        }
    }
    const auto t2=Clock::now();
    for(Byte i=0;i<M;++i) result[i]=decrypt(second[i][choice[i]],secrets[i]);
    const auto t3=Clock::now();
    for(Byte i=0;i<M;++i) check(result[i]==table[i][choice[i]]);
    using Ms=std::chrono::duration<double,std::milli>;
    if(id>=0) std::printf("%d,%d,%d,%zu,%zu,%.6f,%.6f,%.6f\n",id,M,2*M,
        sizeof(second),sizeof(first),Ms(t2-t1).count(),Ms((t1-t0)+(t3-t2)).count(),Ms(t3-t0).count());
}

Word hex(const char* s) {
    Word w{};
    for(auto& b:w) {
        check(std::sscanf(s,"%2hhx",&b)==1);
        s+=2;
    }
    return w;
}
template<unsigned D> void testPacking() {
    for(int start=0;start<3329;start+=256) {
        poly in,out;
        Bytes<D*32> buf;
        for(int i=0;i<256;++i) in.coeffs[i]=(start+i)%3329;
        compress<D>(buf.data(),in);
        decompress<D>(out,buf.data());
        for(int i=0;i<256;++i) {
            int x=in.coeffs[i];
            int v=((x*(1<<D)+1664)/3329)%(1<<D);
            for(unsigned j=0;j<D;++j) {
                unsigned bit=i*D+j;
                check(((buf[bit/8]>>(bit%8))&1)==((v>>j)&1));
            }
            check(out.coeffs[i]==((v*3329+(1<<(D-1)))>>D));
        }
    }
}
} // namespace

int main() {
    // Bouncy Castle, RijndaelTest.java, vector 21 (256-bit block and key).
    auto k=hex("2b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfe");
    auto m=hex("3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c8");
    auto c=hex("a49406115dfb30a40418aafa4869b7c6a886ff31602a7dd19c889dc64f7e4e7a");
    check(rijndael<false>(k,m)==c);
    check(rijndael<true>(k,c)==m);
    testPacking<9>();
    testPacking<3>();
    std::puts("trial,four_way_ots,choice_bits,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms");
    for(int i=-2;i<32;++i) {
        trial<64>(i);
        trial<128>(i);
    }
}
