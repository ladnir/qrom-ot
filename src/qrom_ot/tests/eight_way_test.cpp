#include "batch.hpp"
#include "eight_rows.hpp"
#include <algorithm>
#include <iostream>
#include <openssl/types.h>
#include <stdexcept>
#include <string_view>

using namespace qrom_ot::batch;
namespace rows=qrom_ot::rows;
namespace row=rows::eight;
namespace {
void check(bool ok,const char* why) {
    if (!ok) throw std::runtime_error(why);
}
template<class F> void rejects(F f,std::string_view reason) {
    try {f();}
    catch (const std::invalid_argument& e) {
        if (reason==e.what()) return;
        throw;
    }
    throw std::runtime_error("accepted invalid packet");
}

void codecs() {
    rows::Key key{};
    for (auto& poly:key) poly.fill(row::q-1);
    std::array<Byte,row::key_bytes> wire;
    row::write_key(wire,key);
    check(row::read_key(wire)==key,"maximal shift");
    for (auto& x:wire) if (++x) break;
    rejects([&]{row::read_key(wire);},"noncanonical eight-way shift");
    wire.fill(0);
    wire.back()=0xff;
    rejects([&]{row::read_key(wire);},"noncanonical eight-way shift");
    // At exact multiples of q^4, the low reciprocal needs the carry.
    for (unsigned i=0;i<1536;++i) key[i/512][i%512]=i%5==4 ? (i*29)%row::q : 0;
    row::write_key(wire,key);
    check(row::read_key(wire)==key,"shift reciprocal correction");
    for (unsigned i=0;i<1536;++i) key[i/512][i%512]=(i*1717+99)%row::q;
    row::write_key(wire,key);
    check(row::read_key(wire)==key,"shift word boundaries");
    rows::HeadOffset head;
    for (auto& p:head) p.fill(153);
    auto h=row::pack_head(head);
    check(row::unpack_head(h)==head,"maximal head");
    for (auto& x:h) if (++x) break;
    rejects([&]{row::unpack_head(h);},"noncanonical eight-way head");
    for (unsigned j=0;j<1024;++j) head[j/512][j%512]=(71*j+83)%154;
    check(row::unpack_head(row::pack_head(head))==head,"chunk boundaries");
}

void decoder() {
    rows::Label mu{1};
    auto code=row::encode(mu);
    // Encoding the constant message 1 gives exactly the Lean generator.
    for (unsigned j=0;j<308;++j) {
        const auto exponent=(j+36)%308;
        check(code[j]==(exponent<37 && ((0x1cc2b989a1ULL>>exponent)&1)),"BCH generator");
    }
    for (unsigned i=0;i<mu.size();++i) mu[i]=Byte(127*i+29);
    code=row::encode(mu);
    row::Residues w;
    for (unsigned i=0;i<308;++i) w[i]=code[i]*(row::circle/2);
    check(row::decode(w)==mu,"noiseless decode");
    for (unsigned i:{0,103,271,307}) w[i]=row::circle/2-w[i];
    check(row::decode(w)==mu,"four hard errors");
    for (unsigned i=0;i<308;++i) w[i]=code[i]*(row::circle/2);
    // Nine slightly wrong decisions violate the strict nine-set bound.
    // The all-flips prefix must recover this nonzero seed in the list.
    for (unsigned i=0;i<9;++i) w[i]=row::circle/4+(code[i] ? -1 : 1);
    check(row::decode(w)==mu,"list fallback");
    w.fill(row::circle/4);
    check(row::decode(w)==rows::Label{},"canonical tie break");
}

#ifdef QROM_TEST_FORCE_BRANCHES
std::size_t forced=0;
bool force_row=false;
unsigned counter=0;

// Known uniform words under the rejection cutoff. Include both endpoints
// of the tape distribution. The expected products below use schoolbook
// negacyclic convolution, independent of the FFT and the integer kernel.
unsigned coin(unsigned i) {
    if (i<3072) return i%4==0 || i%4==3 ? 102 : 0;
    return (i*53+127)%65000;
}
void row_reference() {
    rows::Matrix A;
    std::array<rows::Key,8> keys;
    rows::HeadOffset du;
    row::TailOffsets shifts;
    unsigned state=42;
    auto fill=[&](auto& poly) {
        for (auto& x:poly) {
            state=state*1664525+1013904223;
            x=state%row::q;
        }
    };
    for (auto& r:A) for (auto& p:r) fill(p);
    for (auto& k:keys) for (auto& p:k) fill(p);
    for (auto& p:du) fill(p);
    for (auto& p:shifts) fill(p);
    std::array<rows::Label,8> seeds;
    force_row=true;
    const auto ct=row::encrypt(A,keys,du,shifts,seeds);
    force_row=false;
    const auto head=row::unpack_head(ct.head);
    unsigned next=3072;
    auto rounded=[&](unsigned a,unsigned j,unsigned bins,int offset) {
        std::int64_t v=offset;
        for (unsigned b=0;b<3;++b) {
            const auto& f=a<2 ? A[b][a] : keys[a-2][b];
            for (unsigned i=0;i<512;++i) {
                const unsigned pos=2*(512*b+i);
                const int y=int(coin(pos))-int(coin(pos+1));
                v+=(j<i ? -y : y)*f[(j+512-i)%512];
            }
        }
        const int z=(v%row::q+row::q)%row::q;
        return (bins*z+coin(next++)%bins-bins/2+row::q/2)/row::q%bins;
    };
    for (unsigned i=0;i<2;++i) for (unsigned j=0;j<512;++j)
        check(head[i][j]==rounded(i,j,154,du[i][j]),"head coefficient");
    for (unsigned a=0;a<8;++a) {
        const auto c=row::encode(seeds[a]);
        const auto bit=[&](unsigned i){return (ct.hints[a][i/8]>>(i%8))&1;};
        for (unsigned j=0;j<308;++j) {
            unsigned hi=c[j]^(j<272 ? 0 : bit(j+36));
            check(bit(j)+2*hi==rounded(2+a,j,4,shifts[a][j]),"tail coefficient");
        }
    }
}
#endif
template<unsigned N>
void roundtrip(std::array<std::size_t,4> sizes) {
    const Session sid{Byte(N/8)};
    eight_way::Receiver<N> r(sid);
    eight_way::Sender<N> s(sid);
    std::array<Byte,N/8> choices;
    std::array<std::array<Block,2>,N> messages;
    for (unsigned j=0;j<N/8;++j) choices[j]=Byte(67*j+19);
    for (unsigned i=0;i<N;++i) for (unsigned a=0;a<2;++a)
        for (unsigned j=0;j<16;++j) messages[i][a][j]=Byte(i+73*a+3*j);
#ifdef QROM_TEST_FORCE_BRANCHES
    forced=N==128 ? 65 : 108;
#endif
    auto first=r.start_fs();
#ifdef QROM_TEST_FORCE_BRANCHES
    check(!forced,"branch draw");
#endif
    auto response=s.respond(first);
    auto correction=r.correct(response,choices);
    auto payload=s.deliver(correction,messages);
    check(sizes==std::array{first.size(),response.size(),correction.size(),payload.size()},"packet lengths");
    auto out=r.finish(payload);
    for (unsigned i=0;i<N;++i) check(out[i]==messages[i][(choices[i/8]>>(i%8))&1],"selected message");
    rejects([&]{r.finish(payload);},"unexpected batch OT flight");
    rejects([&]{s.respond(first);},"unexpected batch OT flight");
}

void malformed() {
    for (unsigned i=0;i<6;++i) {
        const Session sid{Byte(100+i)};
        eight_way::Sender<128> s(sid);
        eight_way::Receiver<128> r(sid);
        auto first=r.start_fs();
        if (i==0) {
            first.pop_back();
            rejects([&]{s.respond(first);},"wrong eight-way key length");
        } else if (i==1) {
            std::fill_n(first.begin(),row::key_bytes,255);
            rejects([&]{s.respond(first);},"noncanonical eight-way shift");
        } else {
            auto response=s.respond(first);
            if (i==2) {
                response[106+930]=154;
                rejects([&]{r.correct(response,{});},"noncanonical last head digit");
            } else if (i==3) {
                response.back()^=0xc0;
                rejects([&]{r.correct(response,{});},"label consistency check failed");
            } else if (i==4) {
                response.pop_back();
                rejects([&]{r.correct(response,{});},"wrong eight-way response length");
            } else {
                auto c=r.correct(response,{});
                auto y=s.deliver(c,{});
                y.pop_back();
                rejects([&]{r.finish(y);},"wrong payload length");
            }
        }
        rejects([&]{s.respond(first);},"unexpected batch OT flight");
    }
}
}

#ifdef QROM_TEST_FORCE_BRANCHES
extern "C" int __real_RAND_bytes(unsigned char*,int);
extern "C" int __wrap_RAND_bytes(unsigned char* dst,int size) {
    if (!force_row) return __real_RAND_bytes(dst,size);
    check(size%2==0,"unaligned draw");
    for (int i=0;i<size;i+=2) {
        const unsigned v=coin(counter++);
        dst[i]=Byte(v); dst[i+1]=Byte(v>>8);
    }
    return 1;
}

extern "C" int __real_RAND_priv_bytes_ex(OSSL_LIB_CTX*,unsigned char*,std::size_t,unsigned);
extern "C" int __wrap_RAND_priv_bytes_ex(OSSL_LIB_CTX* ctx,unsigned char* dst,std::size_t n,unsigned bits) {
    if (forced) {
        check(n==forced,"forced choice length");
        for (std::size_t i=0;i<n;++i) dst[i]=Byte(i%8);
        forced=0;
        return 1;
    }
    return __real_RAND_priv_bytes_ex(ctx,dst,n,bits);
}
#endif

int main() {
#ifdef QROM_TEST_FORCE_BRANCHES
    row_reference();
#endif
    codecs();
    decoder();
    roundtrip<128>({189085,130255,32,4130});
    roundtrip<256>({314172,216134,64,8226});
    malformed();
    std::cout << "eight-way OT tests passed\n";
}
