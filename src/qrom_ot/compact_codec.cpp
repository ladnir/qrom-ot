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

void write_key(std::span<std::uint8_t,2549> dst,const Key& key) {write_q<1536,2549>(dst,key);}
Key read_key(std::span<const std::uint8_t,2549> src) {return read_q<1536,2549,Key>(src);}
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
