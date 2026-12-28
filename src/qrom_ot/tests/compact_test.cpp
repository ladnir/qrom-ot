#include "../compact_rows.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
#include <gmp.h>

namespace {
using namespace qrom_ot::rows;
namespace small=qrom_ot::rows::compact;
void check(bool ok,const char* msg) { if (!ok) throw std::runtime_error(msg); }
template<class F> void reject(F&& f) {
    try { f(); } catch(const std::invalid_argument&) {return;}
    throw std::runtime_error("accepted noncanonical radix encoding");
}

// Independent integer Horner encoding for mixed radices, least significant first.
template<unsigned N,class Radix,class Digit>
std::array<std::uint8_t,N> wire_ref(unsigned count,Radix radix,Digit digit) {
    mpz_t z;
    mpz_init(z);
    for (unsigned j=count;j--;) {
        mpz_mul_ui(z,z,radix(j));
        mpz_add_ui(z,z,digit(j));
    }
    std::array<std::uint8_t,N> out{};
    std::size_t bytes=0;
    check(mpz_sizeinbase(z,2)<=8*N,"invalid reference length");
    mpz_export(out.data(),&bytes,-1,1,0,0,z);
    mpz_clear(z);
    return out;
}
template<class Wire>
void increment(Wire& x) {for (auto& b:x) if (++b) break;}

void test_wire(std::mt19937& prng) {
    Key key;
    small::TailOffsets offsets;
    small::Bins bins;
    for (unsigned t=0;t<3;++t) {
        auto digit=[&](unsigned radix){return t==0 ? 0 : t==1 ? radix-1 : unsigned(prng()%radix);};
        for (auto& row:key) for(auto& x:row) x=digit(9901);
        for (auto& row:offsets) for(auto& x:row) x=digit(9901);
        for (auto& row:bins.head) for(auto& x:row) x=digit(130);
        for (auto& row:bins.tail) for(auto& x:row) x=digit(6);
        std::array<std::uint8_t,2560> k;
        for (unsigned i=0;i<512;++i) {
            auto word=wire_ref<5>(3,[](unsigned){return 9901;},[&](unsigned j){return key[j][i];});
            std::copy(word.begin(),word.end(),k.begin()+5*i);
        }
        auto o=wire_ref<1052>(634,[](unsigned){return 9901;},[&](unsigned j){return offsets[j/317][j%317];});
        auto c=wire_ref<1104>(1658,[](unsigned j){return j<1024 ? 130 : 6;},[&](unsigned j){
            return j<1024 ? unsigned(bins.head[j/512][j%512]) : bins.tail[(j-1024)/317][(j-1024)%317];});
        decltype(k) kp;
        decltype(o) op;
        small::write_key(kp,key);
        small::write_offsets(op,offsets);
        check(k==kp && o==op && c==small::pack(bins),"wire digits differ from integer reference");
        auto decoded=small::unpack(c);
        check(small::read_key(k)==key && small::read_offsets(o)==offsets &&
              decoded.head==bins.head && decoded.tail==bins.tail,"radix decoder mismatch");
        if (t!=1) continue;
        for (unsigned i : {0u,255u,511u}) {
            auto bad=k;
            // Each maximal triple encodes q^3-1. Reject q^3 at any position.
            for (unsigned j=0;j<5;++j) if (++bad[5*i+j]) break;
            reject([&]{small::read_key(bad);});
        }
        for (auto& row:key) {
            row.back()=small::q;
            reject([&]{small::write_key(kp,key);});
            row.back()=small::q-1;
        }
        increment(o);increment(c);
        reject([&]{small::read_offsets(o);});reject([&]{small::unpack(c);});
        k.fill(255);o.fill(255);c.fill(255);
        reject([&]{small::read_key(k);});reject([&]{small::read_offsets(o);});reject([&]{small::unpack(c);});
    }
}

unsigned multiply(unsigned a,unsigned b) {
    unsigned r=0;
    for (;b;b>>=1) {
        if (b&1) r^=a;
        a<<=1;
        if (a&512) a^=0x211;
    }
    return r;
}
void test_bch(std::mt19937& prng) {
    Label m;
    std::array<unsigned,317> pos;
    std::iota(pos.begin(),pos.end(),0);
    for (unsigned t=0;t<80;++t) {
        for (auto& x:m) x=prng();
        auto c=small::encode(m);
        unsigned root=1;
        for (unsigned j=1;j<=10;++j) {
            root=multiply(2,root);
            unsigned r=0;
            for (unsigned k=317;k--;) r=multiply(r,root)^c[k];
            check(r==0,"BCH word has a nonzero defining syndrome");
        }
        for (unsigned j=0;j<272;++j)
            check(c[j+45]==((m[j/8]>>(j%8))&1),"BCH data coordinate mismatch");
        std::shuffle(pos.begin(),pos.end(),prng);
        const unsigned e=t%11, unknown=(10-e)/2;
        small::Residues w;
        for (unsigned j=0;j<317;++j) w[j]=c[j]*(small::circle/2);
        // e erased positions, some with hard bits correct. All e have equal
        // reliability. The other unknown hard errors are at the wrong center.
        for (unsigned i=0;i<e;++i) {
            const auto j=pos[i];
            const auto wrong=(i+t)%3!=0;
            // q*390 = 2 mod 4. These two integral distances differ by one;
            // exact ties in quarter distances require half-integer residues.
            const int from_center=small::circle/4+int(wrong);
            w[j]=(w[j]+from_center)%small::circle;
        }
        for (unsigned i=e;i<e+unknown;++i) {
            const auto j=pos[i];
            w[j]=(w[j]+small::circle/2)%small::circle;
        }
        check(small::decode(w)==m,"errors-and-erasures decoding failed");
        if (t<10) {
            for (unsigned j=0;j<317;++j) w[j]=c[j]*small::circle/2;
            for (unsigned i=0;i<10;++i) {
                auto j=pos[i];
                w[j]=(w[j]+small::circle/4+1)%small::circle;
            }
            check(small::decode(w)==m,"ten tied unreliable bits failed");
        }
    }
    // X^317 + (X^317 mod G) is a mother-code word whose only omitted
    // nonzero coordinate is 317. Its projection cannot be within five
    // flips of any shortened word, by distance eleven. Make every bit
    // equally reliable so only the zero-erasure trial is admissible.
    Label one{}, highest{};
    one[0]=1;
    highest.back()=128;
    const auto generator=small::encode(one), last=small::encode(highest);
    auto projected=small::encode(m);
    for (unsigned j=0;j<45;++j)
        projected[j]^=(j ? last[j-1] : 0)^(last[44]&generator[j]);
    small::Residues centers;
    for (unsigned j=0;j<317;++j) centers[j]=projected[j]*(small::circle/2);
    check(small::decode(centers)==Label{},"outside-shortening root must yield empty-list label");
}
}
int main() {
    std::mt19937 prng(0xe7a53b);
    test_wire(prng);
    test_bch(prng);
    std::cout<<"compact wire and BCH checks passed\n";
}
