// Independent receiving endpoint for the interactive and four-round batches. The oracle,
// fixed-choice public keys, RS checks and the output projection are derived
// from the wire specification. Only the separately tested lattice decoder
// and Sender's public packet API are shared with the implementation.
#include "../batch.hpp"
#include "../rows.hpp"
#include "../compact_rows.hpp"
#include <gmp.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <string>

#ifdef QROM_OT_BATCH_BLAKE3
#include <blake3.h>
#else
#include <openssl/evp.h>
#endif

namespace {
using namespace qrom_ot::batch;
namespace rows = qrom_ot::rows;
using rows::Label;
using Word = std::uint64_t;
constexpr std::size_t interactive_checks = 1989;

void require(bool valid, const char* reason) {
    if (!valid) throw std::runtime_error(reason);
}
void append(Packet& buf, Input src) {
    buf.insert(buf.end(), src.begin(), src.end());
}
Packet integer(Word x, std::size_t size) {
    Packet out(size);
    for (Byte& b : out) { b = static_cast<Byte>(x); x >>= 8; }
    return out;
}
Word value(Input src) {
    Word v=0;
    for (auto p=src.rbegin(); p!=src.rend(); ++p) v = (v<<8) | *p;
    return v;
}
Packet pattern(std::size_t n, unsigned start, unsigned step) {
    Packet out;
    for (std::size_t i=0; i<n; ++i) out.push_back(Byte(start + step*i));
    return out;
}
struct Oracle {
    Packet prefix;
    const bool compact;
    const int q;
    Oracle(const Session& sid,bool small,unsigned raw,bool paired) : compact(small),q(small ? 9901 : 65437) {
        const std::string domain=(paired ? "qrom-ot/four-" : "qrom-ot/batch")+std::to_string(raw)+(compact ? "/v2" : "/v1");
        for (char c : domain) prefix.push_back(Byte(c));
        prefix.push_back(0);
        append(prefix,sid);
    }
    Packet digest(std::string_view domain, std::initializer_list<Input> pieces, std::size_t n) const {
        Packet msg=prefix;
        for (char c : domain) msg.push_back(Byte(c));
        msg.push_back(0);
        for (Input part : pieces) append(msg,part);
        Packet result(n);
#ifdef QROM_OT_BATCH_BLAKE3
        blake3_hasher hash;
        blake3_hasher_init(&hash);
        blake3_hasher_update(&hash,msg.data(),msg.size());
        blake3_hasher_finalize(&hash,result.data(),result.size());
#else
        std::unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)> ctx(EVP_MD_CTX_new(),EVP_MD_CTX_free);
        require(ctx && EVP_DigestInit_ex(ctx.get(),EVP_shake256(),nullptr) == 1 &&
                EVP_DigestUpdate(ctx.get(),msg.data(),msg.size()) == 1 &&
                EVP_DigestFinalXOF(ctx.get(),result.data(),result.size()) == 1,"SHAKE failure");
#endif
        return result;
    }
    std::vector<unsigned> field(std::string_view domain, Input data, std::size_t n) const {
        std::vector<unsigned> out;
        for (unsigned ctr=0; out.size()<n; ++ctr) {
            const auto block = digest(domain,{data,integer(ctr,4)},2048);
            for (std::size_t i=0; i<block.size() && out.size()<n; i+=2) {
                unsigned x=block[i]+256u*block[i+1];
                if (x<unsigned(65536/q*q)) out.push_back(x%q);
            }
        }
        return out;
    }
};

int branch(unsigned i) { return (i ^ (i>>1)) & 1; }
int shift(unsigned i,unsigned col) { return (i*(19+col)+col*11+1)%512; }
int sign(unsigned i,unsigned col) { return (i+col)%3 ? 1 : -1; }

Packet first_flight(const Oracle& oracle, unsigned raw, bool paired) {
    Packet first;
    first.reserve(raw*(oracle.compact ? 2693 : 3216));
    for (unsigned i=0; i<raw; ++i) {
        const unsigned b = paired ? i%4 : branch(i);
        auto ix = integer(i,2);
        const auto A = oracle.field("A",ix,3072);
        ix.push_back(Byte(b));
        auto z = pattern(72,13*i+41,7), own=pattern(72,11*i+83,9);
        Packet pre=ix;
        append(pre,z);
        const auto f = oracle.field("F",pre,1536);
        Packet t;
        std::array<unsigned,1536> digits;
        t.reserve(3072);
        for (unsigned r=0; r<3; ++r) {
            for (int k=0; k<512; ++k) {
                // Chosen public key has secrets +/- X^shift and error X^r.
                int x = int(k==int(r)) - int(f[512*r+k]);
                for (unsigned col=0; col<2; ++col) {
                    int j = k-shift(i,col);
                    x += sign(i,col)*(j<0 ? -1 : 1)*int(A[512*(2*r+col)+((j+512)%512)]);
                }
                x=(x%oracle.q+oracle.q)%oracle.q;
                digits[512*r+k]=x;
                if (!oracle.compact) {t.push_back(Byte(x)); t.push_back(Byte(x>>8));}
            }
        }
        if (oracle.compact) {
            mpz_t z;
            mpz_init(z);
            for (unsigned k=digits.size();k--;) {
                mpz_mul_ui(z,z,oracle.q);
                mpz_add_ui(z,z,digits[k]);
            }
            t.resize(2549);
            std::size_t count;
            mpz_export(t.data(),&count,-1,1,0,0,z);
            mpz_clear(z);
        }
        auto other=oracle.digest("H",{ix,t,own},72);
        for (std::size_t k=0; k<z.size(); ++k) other[k]^=z[k];
        append(first,t);
        if (paired) {
            // GF(4) multiplication table, polynomial basis mod X^2 + X + 1.
            constexpr unsigned table[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
            for (unsigned k=0;k<own.size();++k)
                for (unsigned j=0;j<8;j+=2)
                    own[k]^=Byte(table[b][(other[k]>>j)&3]<<j);
            append(first,own);
            append(first,other);
        } else {
            append(first,b ? other : own);
            append(first,b ? own : other);
        }
    }
    return first;
}

// Schoolbook GF(2^64). Construct the trace-dual basis by inverting the Gram
// matrix explicitly, independent of the production polynomial-bit shortcut.
Word mul(Word a, Word b) {
    Word product = 0;
    while (b) {
        if (b&1) product ^= a;
        a = (a<<1) ^ ((a>>63) ? 0x1b : 0);
        b >>= 1;
    }
    return product;
}
Word trace(Word x) {
    Word r=0;
    for (unsigned i=0;i<64;++i) { r^=x; x=mul(x,x); }
    require(r<2,"invalid field trace");
    return r;
}
struct Dual {
    Word trace_mask=0;
    std::array<Word,64> basis{};
    Dual() {
        std::array<Word,64> lhs{};
        for (unsigned i=0;i<64;++i) trace_mask |= trace(Word(1)<<i)<<i;
        for (unsigned i=0;i<64;++i) {
            basis[i]=Word(1)<<i;
            for (unsigned j=0;j<64;++j)
                lhs[i] |= Word(tr(mul(Word(1)<<i,Word(1)<<j)))<<j;
        }
        for (unsigned i=0;i<64;++i) {
            unsigned p=i;
            while (p<64 && ((lhs[p]>>i)&1)==0) ++p;
            require(p<64,"singular trace pairing");
            std::swap(lhs[i],lhs[p]); std::swap(basis[i],basis[p]);
            for (unsigned j=0; j<64; ++j) if (j!=i && ((lhs[j]>>i)&1)) {
                lhs[j]^=lhs[i]; basis[j]^=basis[i];
            }
        }
    }
    unsigned tr(Word x) const { return std::popcount(x & trace_mask) % 2; }
};

template<class T, class U>
void sum(T& x,const U& y) {
    require(x.size()==y.size(),"wrong xor size");
    for (std::size_t i=0;i<x.size();++i) x[i]^=y[i];
}

template<bool Small, std::size_t raw, bool paired>
std::array<Label,raw> decode(const Oracle& oracle, Input packet, Input rho) {
    const auto pub = oracle.field("DU",{},1024);
    rows::HeadOffset du{};
    for (unsigned i=0;i<1024;++i) du[i/512][i%512]=pub[i];
    auto gamma = oracle.digest("tweak",{rho},34);
    gamma[0] &= 0xfe;
    std::size_t pos=34;
    std::conditional_t<Small,rows::compact::TailOffsets,rows::TailOffsets> offsets;
    if constexpr (Small) {
        mpz_t z;
        mpz_init(z);
        mpz_import(z,1052,-1,1,0,0,packet.data()+pos);
        pos+=1052;
        for (auto& poly:offsets) for (auto& x:poly) x=mpz_tdiv_q_ui(z,z,9901);
        require(mpz_sgn(z)==0,"invalid packed offsets");
        mpz_clear(z);
    } else for (auto& poly:offsets) for (auto& x:poly) {
        x=value(packet.subspan(pos,2)); pos+=2;
        require(x<rows::modulus,"invalid sender offset");
    }
    std::array<Label,raw> c;
    for (unsigned i=0;i<(paired ? raw/2 : raw);++i) {
        rows::Secret sk{};
        for (unsigned col=0;col<2;++col) sk[col][shift(i,col)]=std::int8_t(sign(i,col));
        std::conditional_t<Small,rows::compact::Packed,rows::Packed> row;
        const unsigned a=paired ? i%4 : branch(i);
        std::copy_n(packet.begin()+pos+(a/2)*row.size(),row.size(),row.begin());
        pos+=(paired ? 2 : 1)*row.size();
        Label seed;
        if constexpr (Small) seed=rows::compact::decrypt(sk,a%2,du,offsets,row);
        else seed=rows::decrypt(sk,a%2,du,offsets,row);
        if constexpr (paired) {
            auto pad=oracle.digest("seed-pad",{integer(i,2),integer(a,1),seed},68);
            sum(pad,packet.subspan(pos+68*a,68));
            for (unsigned j=0;j<2;++j) {
                std::copy_n(pad.begin()+34*j,34,c[2*i+j].begin());
                if ((a>>(1-j))&1) sum(c[2*i+j],gamma);
            }
            pos+=272;
        } else {
            c[i]=seed;
            if (a) sum(c[i],gamma);
        }
    }
    return c;
}

template<unsigned count,std::size_t raw>
void check_tags(const Oracle& oracle, Input rho, Input eta, Input tags, const std::array<Label,raw>& c) {
    require(tags.size()==(2*count+7)/8 && ((2*count)%8==0 || tags.back() < (1u<<((2*count)%8))),"wrong tag length or padding");
    auto coeff=oracle.digest("checks",{rho},8*count);
    const Dual dual;
    for (unsigned j=0;j<count;++j) {
        const Word t=j^(j>>1);
        Word b=value(Input(coeff).subspan(8*j,8));
        if (!b) b=1;
        std::array<Word,(raw+63)/64> eval;
        eval[0]=b;
        for (unsigned k=1;k<eval.size();++k) eval[k]=mul(eval[k-1],t);
        Label x{};
        for (unsigned i=0;i<raw;++i)
            if (dual.tr(mul(dual.basis[i%64],eval[i/64]))) sum(x,c[i]);
        const unsigned v=x[0]&1;
        const auto bit=oracle.digest("bit",{eta,rho,integer(j,2),integer(v,1),x},1)[0]&1;
        require(((tags[(2*j+v)/8]>>((2*j+v)%8))&1)==bit,"reference receiver rejected sender tag");
    }
}

template<bool Small,bool FS=false,unsigned outputs=128,bool paired=false>
void exercise() {
    static_assert(outputs==128 || (outputs==256 && FS));
    constexpr unsigned raw=outputs+(paired ? 64 : 41);
    constexpr unsigned groups=paired ? raw/2 : raw;
    Session sid;
    const auto name=pattern(sid.size(),0x95,3);
    std::copy(name.begin(),name.end(),sid.begin());
    Oracle oracle(sid,Small,raw,paired);
    const auto first=first_flight(oracle,groups,paired);
    require(first.size()==groups*(Small ? 2693 : 3216),"wrong first flight length");
#ifndef QROM_OT_BATCH_BLAKE3
    // SHAKE-suite fixture: hashlib's SHA-256 of an independently generated Python/struct.pack transcript.
    constexpr std::array<Byte,32> expected{
        0x25,0xe0,0x20,0xe8,0xed,0x83,0x46,0xb9,0x6d,0x41,0x18,0x2c,0xfe,0x15,0x1b,0xb3,
        0xd0,0x01,0x79,0x36,0xbe,0x5a,0x26,0x54,0x9b,0x8c,0x31,0xba,0xb5,0x7c,0x19,0x90};
    std::array<Byte,32> md;
    unsigned length=0;
    if constexpr (!Small && outputs==128 && !paired) require(EVP_Digest(first.data(),first.size(),md.data(),&length,EVP_sha256(),nullptr)==1 &&
            length==md.size() && md==expected,"first flight KAT failed");
#endif

    using BinarySender=std::conditional_t<outputs==128,Sender,Sender256>;
    std::conditional_t<paired,four_way::Sender<outputs>,BinarySender> sender(sid,Small ? Profile::compact : Profile::reference);
    constexpr unsigned body_size=(Small ? 34+1052+raw*1104 : 34+2*281*2+raw*1298)
                                 + (paired ? 272*groups : 0);
    constexpr unsigned count=paired ? (outputs==256 ? 4864 : 3456) : FS ? (outputs==256 ? 4608 : 3200) : interactive_checks;
    Packet rho,opening;
    if constexpr (FS) {
        opening=sender.respond(first);
        require(opening.size()==body_size+(2*count+7)/8,"wrong FS response length");
        auto a=oracle.digest("fs-first",{first},52);
        auto b=oracle.digest("bind",{Input(opening).first(body_size)},52);
        rho=oracle.digest("fs-challenge",{a,b},34);
    } else {
        const auto hash=sender.commit(first);
        rho=pattern(34,0x2d,19);
        opening=sender.open(rho);
        require(opening.size()==body_size+(2*count+7)/8,"wrong opening length");
        require(oracle.digest("bind",{Input(opening).first(body_size)},52)==hash,"digest mismatch");
    }
    auto c=decode<Small,raw,paired>(oracle,opening,rho);
    check_tags<count>(oracle,rho,Input(opening).first(34),Input(opening).subspan(body_size),c);

    Packet correction=pattern(outputs/8,0x98,31);
    std::array<Word,outputs/64> seed;
    for (unsigned k=0;k<seed.size();++k) seed[k]=value(Input(correction).subspan(8*k,8));
    const auto choices=pattern(outputs/8,0x61,23);
    append(correction,choices);
    std::array<Label,outputs> mixed;
    for (unsigned j=0;j<outputs;++j) {
        mixed[j]=c[j];
        Word extra=mul(seed[j/64],Word(1)<<(j%64));
        for (unsigned k=0;k<raw-outputs;++k)
            if ((extra>>k)&1) sum(mixed[j],c[outputs+k]);
        correction[outputs/8+j/8]^=Byte((mixed[j][0]&1)<<(j%8));
    }
    std::conditional_t<outputs==128,Messages,Messages256> msgs;
    for (unsigned j=0;j<outputs;++j) for (unsigned a=0;a<2;++a)
        for (unsigned k=0;k<16;++k) msgs[j][a][k]=Byte(17*j+93*a+5*k);
    const auto payload=sender.deliver(correction,msgs);
    require(payload.size()==34+32*outputs,"wrong payload length");
    for (unsigned j=0;j<outputs;++j) {
        const unsigned b=(choices[j/8]>>(j%8))&1;
        const auto v=(mixed[j][0]&1);
        auto m=oracle.digest("out",{Input(payload).first(34),integer(j,2),integer(v,1),mixed[j]},16);
        sum(m,Input(payload).subspan(34+16*(2*j+b),16));
        require(std::equal(m.begin(),m.end(),msgs[j][b].begin()),"reference receiver decrypted wrong message");
    }
}
} // namespace

int main() {
    exercise<false>();
    exercise<true>();
    exercise<false,true>();
    exercise<true,true>();
    exercise<false,true,256>();
    exercise<true,true,256>();
    exercise<false,true,128,true>();
    exercise<true,true,128,true>();
    exercise<false,true,256,true>();
    exercise<true,true,256,true>();
    std::cout << "batch wire reference passed\n";
}
