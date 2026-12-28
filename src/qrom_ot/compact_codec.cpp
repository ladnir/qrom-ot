#include "eight_rows.hpp"
#include "compact_rows.hpp"
#include <algorithm>
#include <bit>
#include <cstring>
#include <gmp.h>
#include <stdexcept>

namespace qrom_ot::rows::compact {
namespace {
using Limb = mp_limb_t;
static_assert(GMP_NUMB_BITS == 64 && std::endian::native == std::endian::little);

template<unsigned Base, unsigned N>
using Words = std::array<Limb, (std::bit_width(Base-1)*N+63)/64+2>;

mp_size_t used(const Limb* x, mp_size_t n) {
    while (n && x[n-1]==0) --n;
    return n;
}

// Small chunks fit in a machine word. At larger sizes split at powers of
// two, using GMP's fast products and divisions and cached powers of the radix.
template<unsigned Base> struct Powers {
    struct Power { Words<Base,1024> w; mp_size_t n; };
    std::array<Power,11> p{};
    Powers() {
        p[0].w[0]=Base;
        p[0].n=1;
        for (unsigned k=1; k<p.size(); ++k) {
            const auto& v=p[k-1];
            mpn_sqr(p[k].w.data(),v.w.data(),v.n);
            p[k].n=used(p[k].w.data(),2*v.n);
        }
    }
};

template<unsigned Base>
const auto& powers() { static const Powers<Base> table; return table.p; }

mp_size_t join(Limb* out,const Limb* low,mp_size_t nl,const Limb* high,
               mp_size_t nh,const Limb* power,mp_size_t np) {
    if (!nh) { std::copy_n(low,nl,out); return nl; }
    if (nh>np) mpn_mul(out,high,nh,power,np);
    else mpn_mul(out,power,np,high,nh);
    mp_size_t n=used(out,nh+np);
    if (nl && mpn_add(out,out,n,low,nl)) out[n++]=1;
    return n;
}

template<unsigned Base,unsigned N,class Get>
mp_size_t pack_digits(Limb* out, unsigned first, const Get& get) {
    if constexpr (N*std::bit_width(Base-1)<=64) {
        Limb v=0;
        for (unsigned j=N; j--;) {
            const unsigned digit=get(first+j);
            if (digit>=Base) throw std::invalid_argument("invalid mixed-radix digit");
            v=v*Base+digit;
        }
        out[0]=v;
        return v!=0;
    } else {
        constexpr unsigned low=std::bit_floor(N-1);
        const auto& p=powers<Base>()[std::countr_zero(low)];
        Words<Base,low> l;
        Words<Base,N-low> h;
        const auto nl=pack_digits<Base,low>(l.data(),first,get);
        const auto nh=pack_digits<Base,N-low>(h.data(),first+low,get);
        return join(out,l.data(),nl,h.data(),nh,p.w.data(),p.n);
    }
}

template<unsigned Base,unsigned N,class Set>
void unpack_digits(const Limb* in,mp_size_t n,unsigned first,const Set& set) {
    if constexpr (N*std::bit_width(Base-1)<=64) {
        if (n>1) throw std::invalid_argument("noncanonical mixed-radix integer");
        Limb v=n?in[0]:0;
        for (unsigned j=0; j<N; ++j) {
            set(first+j,unsigned(v%Base));
            v/=Base;
        }
        if (v) throw std::invalid_argument("noncanonical mixed-radix integer");
    } else {
        constexpr unsigned low=std::bit_floor(N-1);
        const auto& p=powers<Base>()[std::countr_zero(low)];
        Words<Base,low> l;
        Words<Base,N-low> h;
        mp_size_t nl=n,nh=0;
        if (n < p.n) std::copy_n(in,n,l.data());
        else {
            // The root can contain unused high bits from a malformed packet.
            if (n-p.n+1>mp_size_t(h.size())) throw std::invalid_argument("noncanonical mixed-radix integer");
            mpn_tdiv_qr(h.data(),l.data(),0,in,n,p.w.data(),p.n);
            nh=used(h.data(),n-p.n+1);
            nl=used(l.data(),p.n);
        }
        unpack_digits<Base,low>(l.data(),nl,first,set);
        unpack_digits<Base,N-low>(h.data(),nh,first+low,set);
    }
}

template<unsigned N,unsigned W,class T>
void write_q(std::span<std::uint8_t,W> wire,const T& x) {
    constexpr unsigned width=std::tuple_size_v<typename T::value_type>;
    Words<q,N> words{};
    pack_digits<q,N>(words.data(),0,[&](unsigned i){return x[i/width][i%width];});
    std::memcpy(wire.data(),words.data(),W);
}

template<unsigned N,unsigned W,class T>
T read_q(std::span<const std::uint8_t,W> wire) {
    constexpr unsigned width=std::tuple_size_v<typename T::value_type>;
    Words<q,N> words{};
    std::memcpy(words.data(),wire.data(),W);
    T result;
    unpack_digits<q,N>(words.data(),used(words.data(),(W+7)/8),0,
        [&](unsigned i,unsigned v){result[i/width][i%width]=v;});
    return result;
}
}

namespace {
constexpr std::uint64_t q2 = std::uint64_t(q) * q;
constexpr std::uint64_t q3 = q2 * q;
static_assert(q3 <= (std::uint64_t{1} << 40) && std::tuple_size_v<Key> == 3);
}

void write_key(std::span<std::uint8_t,key_bytes> dst,const Key& key) {
    for (std::size_t i=0;i<degree;++i) {
        const unsigned a=key[0][i], b=key[1][i], c=key[2][i];
        if (a>=q || b>=q || c>=q) throw std::invalid_argument("invalid compact key coefficient");
        const std::uint64_t v=a+q*b+q2*c;
        std::memcpy(dst.data()+5*i,&v,5);
    }
}
Key read_key(std::span<const std::uint8_t,key_bytes> src) {
    Key key;
    for (std::size_t i=0;i<degree;++i) {
        std::uint32_t low;
        std::memcpy(&low,src.data()+5*i,4);
        const auto v=low | (std::uint64_t(src[5*i+4])<<32);
        if (v>=q3) throw std::invalid_argument("noncanonical compact key triple");
        // Independent constant divisors let the two quotients execute in parallel.
        const auto hi=v/q2, mid=v/q;
        key[0][i]=v-q*mid;
        key[1][i]=mid-q*hi;
        key[2][i]=hi;
    }
    return key;
}
void write_offsets(std::span<std::uint8_t,1052> dst,const TailOffsets& x) {write_q<634,1052>(dst,x);}
TailOffsets read_offsets(std::span<const std::uint8_t,1052> src) {return read_q<634,1052,TailOffsets>(src);}

Packed pack(const Bins& b) {
    Words<130,1024> h;
    Words<6,634> t;
    std::array<Limb,145> words{};
    const auto nh=pack_digits<130,1024>(h.data(),0,[&](unsigned i){return b.head[i/512][i%512];});
    const auto nt=pack_digits<6,634>(t.data(),0,[&](unsigned i){return b.tail[i/length][i%length];});
    const auto& p=powers<130>()[10];
    join(words.data(),h.data(),nh,t.data(),nt,p.w.data(),p.n);
    Packed wire;
    std::memcpy(wire.data(),words.data(),wire.size());
    return wire;
}
bool is_canonical(const Packed& wire) {
    static const Packed maximum = [] {
        Bins bins;
        for (auto& h : bins.head) h.fill(head_bins - 1);
        for (auto& t : bins.tail) t.fill(tail_bins - 1);
        return pack(bins);
    }();
    return !std::lexicographical_compare(maximum.rbegin(), maximum.rend(),
                                         wire.rbegin(), wire.rend());
}

Bins unpack(const Packed& wire) {
    std::array<Limb,138> words;
    static_assert(sizeof(words)==sizeof(Packed));
    std::memcpy(words.data(),wire.data(),wire.size());
    const auto n=used(words.data(),words.size());
    Words<130,1024> h;
    Words<6,634> t;
    const auto& p=powers<130>()[10];
    mp_size_t nh=n,nt=0;
    if (n<p.n) std::copy_n(words.data(),n,h.data());
    else {
        mpn_tdiv_qr(t.data(),h.data(),0,words.data(),n,p.w.data(),p.n);
        nt=used(t.data(),n-p.n+1);
        nh=used(h.data(),p.n);
    }
    Bins result;
    unpack_digits<130,1024>(h.data(),nh,0,[&](unsigned i,unsigned v){result.head[i/512][i%512]=v;});
    unpack_digits<6,634>(t.data(),nt,0,[&](unsigned i,unsigned v){result.tail[i/length][i%length]=v;});
    return result;
}
}

namespace qrom_ot::rows::eight {
// Five radix-q digits fit in 72 bits. 307 words and a final LE16
// occupy the same 2,765 bytes as one full-width radix conversion.
using Wide=__uint128_t;
constexpr std::uint64_t q2=std::uint64_t(q)*q, q4=q2*q2;
constexpr Wide q5=Wide(q4)*q;
static_assert(q5<(Wide(1)<<72) && 307*9+2==key_bytes);
static_assert(sizeof(Key)==1536*sizeof(std::uint16_t));

void write_key(std::span<Byte,key_bytes> out,const Key& key) {
    std::array<std::uint16_t,1536> digits;
    std::memcpy(digits.data(),key.data(),sizeof(key));
    for (unsigned i=0;i<307;++i) {
        const auto* p=digits.data()+5*i;
        if (p[0]>=q || p[1]>=q || p[2]>=q || p[3]>=q || p[4]>=q)
            throw std::invalid_argument("invalid eight-way key digit");
        const unsigned lo=p[0]+q*p[1],hi=p[2]+q*p[3];
        const Wide w=(lo+q2*hi)+Wide(q4)*p[4];
        std::memcpy(out.data()+9*i,&w,9);
    }
    if (digits.back()>=q) throw std::invalid_argument("invalid eight-way key digit");
    std::memcpy(out.data()+307*9,&digits.back(),2);
}
Key read_key(std::span<const Byte,key_bytes> in) {
    std::array<std::uint16_t,1536> digits;
    // The truncated reciprocal underestimates by < 2^-8 before
    // flooring. At most one correction, with a 95-bit product.
    constexpr Wide reciprocal=(Wide(1)<<80)/q4;
    for (unsigned i=0;i<307;++i) {
        Wide w=0;
        std::memcpy(&w,in.data()+9*i,9);
        if (w>=q5) throw std::invalid_argument("noncanonical eight-way shift");
        const unsigned top=(w*reciprocal)>>80;
        std::uint64_t rest=w-Wide(q4)*top;
        const unsigned carry=rest>=q4;
        rest-=q4*carry;
        const unsigned lo=rest%q2,hi=rest/q2;
        auto* p=digits.data()+5*i;
        p[0]=lo%q; p[1]=lo/q;
        p[2]=hi%q; p[3]=hi/q;
        p[4]=top+carry;
    }
    std::memcpy(&digits.back(),in.data()+307*9,2);
    if (digits.back()>=q) throw std::invalid_argument("noncanonical eight-way shift");
    Key key;
    std::memcpy(key.data(),digits.data(),sizeof(key));
    return key;
}

// Each complete chunk fits in 80 bits. Splitting after five digits
// leaves two native-size integers for the constant-divisor loops.
constexpr std::uint64_t radix5=std::uint64_t(154)*154*154*154*154;
constexpr Wide radix11=Wide(radix5)*radix5*154;
Head pack_head(const HeadOffset& bins) {
    Head out;
    auto digit=[&](unsigned j){ return bins[j/512][j%512]; };
    for (unsigned i=0;i<93;++i) {
        std::uint64_t lo=0,hi=0;
        for (unsigned j=5;j--;) lo=lo*154+digit(11*i+j);
        for (unsigned j=11;j-->5;) hi=hi*154+digit(11*i+j);
        const Wide word=lo+Wide(radix5)*hi;
        std::memcpy(out.data()+10*i,&word,10);
    }
    out.back()=digit(1023);
    return out;
}
HeadOffset unpack_head(const Head& head) {
    HeadOffset bins;
    auto set=[&](unsigned i,unsigned v){bins[i/512][i%512]=v;};
    for (unsigned i=0;i<93;++i) {
        Wide word=0;
        std::memcpy(&word,head.data()+10*i,10);
        if (word>=radix11) throw std::invalid_argument("noncanonical eight-way head");
        std::uint64_t lo=word%radix5,hi=word/radix5;
        for (unsigned j=0;j<5;++j) {
            set(11*i+j,lo%154); lo/=154;
            set(11*i+5+j,hi%154); hi/=154;
        }
        set(11*i+10,hi);
    }
    if (head.back()>=154) throw std::invalid_argument("noncanonical last head digit");
    set(1023,head.back());
    return bins;
}
} // namespace qrom_ot::rows::eight
