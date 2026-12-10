#include "compact_rows.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>

namespace qrom_ot::rows::compact {
namespace {
using Field = std::uint16_t;
using Syndrome = std::array<Field,10>;

struct Bch {
    std::array<Field,1022> power{};
    std::array<unsigned,512> log{};
    std::array<Syndrome,length> column{};
    std::uint64_t generator=0;
    Bch() {
        Field v=1;
        for (unsigned j=0;j<511;++j) {
            log[v]=j;
            power[j]=power[511+j]=v;
            v<<=1;
            if (v & 512) v ^= 0x211; // X^9 + X^4 + 1
        }
        std::array<bool,511> root{};
        for (unsigned j=1;j<=10;++j) {
            unsigned k=j;
            do {root[k]=true; k=(2*k)%511;} while (k!=j);
        }
        std::array<Field,46> polynomial{1};
        unsigned degree=0;
        for (unsigned i=0;i<511;++i) if (root[i]) {
            ++degree;
            for (unsigned j=degree;j>0;--j)
                polynomial[j]=polynomial[j-1]^mul(polynomial[j],power[i]);
            polynomial[0]=mul(polynomial[0],power[i]);
        }
        for (unsigned j=0;j<=degree;++j) generator |= std::uint64_t(polynomial[j])<<j;
        for (unsigned j=0;j<length;++j) for (unsigned t=0;t<10;++t)
            column[j][t]=power[(j*(t+1))%511];
    }
    Field mul(Field a,Field b) const {
        return a && b ? power[log[a]+log[b]] : 0;
    }
    Field div(Field a,Field b) const {
        return a ? power[511+log[a]-log[b]] : 0; // callers establish b != 0
    }
};
const Bch& bch() { static const Bch b; return b; }

Label message(const Code& c) {
    Label m{};
    for (unsigned j=0;j<272;++j) m[j/8] |= c[j+45]<<(j%8);
    return m;
}

// The first 10-e Forney syndromes remove the e known erasure locations.
// Berlekamp--Massey locates the remaining flips. Solve for erased magnitudes
// over GF(512) and verify all ten syndromes and the binary alphabet.
bool trial(const Code& hard,const Syndrome& original,const unsigned* erased,
           unsigned e,Code& candidate) {
    const auto& b=bch();
    Syndrome adjusted=original;
    for (unsigned i=0;i<e;++i)
        for (unsigned j=0;j<9-i;++j)
            adjusted[j]=adjusted[j+1]^b.mul(b.power[erased[i]],adjusted[j]);
    std::array<Field,11> loc{1},prev{1};
    unsigned deg=0,shift=1;
    Field last=1;
    for (unsigned j=0;j<10-e;++j) {
        Field discrepancy=adjusted[j];
        for (unsigned t=1;t<=deg;++t) discrepancy^=b.mul(loc[t],adjusted[j-t]);
        if (!discrepancy) {++shift; continue;}
        const auto saved=loc;
        const Field scale=b.div(discrepancy,last);
        for (unsigned t=shift;t<=10;++t) loc[t]^=b.mul(scale,prev[t-shift]);
        if (2*deg<=j) {
            deg=j+1-deg; prev=saved; last=discrepancy; shift=1;
        } else ++shift;
    }
    if (2*deg+e>10) return false;
    candidate=hard;
    Syndrome remaining=original;
    if (deg) {
        unsigned found=0;
        for (unsigned j=0;j<length && found<deg;++j) {
            const Field z=b.power[511-j];
            Field value=loc[deg];
            for (unsigned k=deg;k>0;--k) value=b.mul(value,z)^loc[k-1];
            if (value) continue;
            if (std::find(erased,erased+e,j)!=erased+e) return false;
            candidate[j]^=1;
            for (unsigned k=0;k<10;++k) remaining[k]^=b.column[j][k];
            ++found;
        }
        if (found!=deg) return false; // includes roots in the shortened positions
    }
    std::array<std::array<Field,11>,10> a{};
    for (unsigned i=0;i<e;++i) {
        for (unsigned j=0;j<e;++j) a[i][j]=b.column[erased[j]][i];
        a[i][e]=remaining[i];
    }
    // Vandermonde on distinct nonzero points. Eliminate, then back-substitute.
    for (unsigned i=0;i<e;++i) {
        unsigned pivot=i;
        while (pivot<e && !a[pivot][i]) ++pivot;
        if (pivot==e) return false;
        if (i!=pivot) std::swap(a[i],a[pivot]);
        for (unsigned k=i+1;k<e;++k) {
            const Field scale=b.div(a[k][i],a[i][i]);
            for (unsigned j=i+1;j<=e;++j) a[k][j]^=b.mul(scale,a[i][j]);
        }
    }
    for (unsigned i=e;i--;) {
        const Field v=b.div(a[i][e],a[i][i]);
        if (v>1) return false;
        if (!v) continue;
        candidate[erased[i]]^=1;
        for (unsigned k=0;k<i;++k) a[k][e]^=a[k][i];
        for (unsigned k=0;k<10;++k) remaining[k]^=b.column[erased[i]][k];
    }
    return remaining==Syndrome{};
}
}

Code encode(const Label& m) {
    const auto gen=bch().generator;
    Code result{};
    std::uint64_t remainder=0;
    for (unsigned i=272;i--;) {
        const unsigned bit=(m[i/8]>>(i%8))&1;
        result[i+45]=bit;
        const unsigned reduce=(remainder>>44)^bit;
        remainder=(remainder<<1)^(gen & (0-std::uint64_t(reduce)));
        remainder &= (UINT64_C(1)<<45)-1;
    }
    for (unsigned i=0;i<45;++i) result[i]=(remainder>>i)&1;
    return result;
}

Label decode(const Residues& w) {
    const auto& b=bch();
    Code hard;
    Syndrome syndrome{};
    std::array<int,length> distance;
    int hard_cost=0;
    for (unsigned j=0;j<length;++j) {
        const int zero=std::min(w[j],circle-w[j]);
        const int one=circle/2-zero;
        hard[j]=one<zero;
        distance[j]=std::min(zero,one);
        hard_cost+=distance[j];
        if (hard[j])
            for (unsigned k=0;k<10;++k) syndrome[k]^=b.column[j][k];
    }
    // Each admissible trial also decodes an already valid hard word to itself.
    if (syndrome==Syndrome{}) return message(hard);

    std::array<unsigned,length> order;
    for (unsigned i=0;i<length;++i) order[i]=i;
    // Only the top eleven can affect an erasure trial. The eleventh tells
    // us whether a tie crosses the last admissible prefix.
    std::partial_sort(order.begin(),order.begin()+11,order.end(),
        [&](unsigned i,unsigned j){return distance[i]>distance[j];});
    Code candidate,best_code;
    int best_cost=std::numeric_limits<int>::max();
    for (unsigned e=0;e<=10;++e) {
        if (e && distance[order[e-1]]==distance[order[e]]) continue;
        if (!trial(hard,syndrome,order.data(),e,candidate)) continue;
        int cost=hard_cost, worst_sum=0;
        unsigned flips=0;
        for (unsigned j=0;j<length;++j) if (candidate[j]!=hard[j]) {
            cost+=circle/2-2*distance[j];
            worst_sum+=circle/2-distance[j];
            ++flips;
        }
        // The decoder lemma implies this candidate is strictly closest if
        // its eleven largest circular distances sum to less than 11*q/4.
        // All changed hard bits precede all unchanged bits in that ordering.
        unsigned needed=11-flips;
        for (unsigned j=0;needed;++j) {
            const unsigned pos=order[j];
            if (candidate[pos]==hard[pos]) {worst_sum+=distance[pos]; --needed;}
        }
        if (4*worst_sum<11*circle) return message(candidate);
        if (cost<best_cost || (cost==best_cost && candidate<best_code)) {
            best_cost=cost;
            best_code=candidate;
        }
    }
    return best_cost==std::numeric_limits<int>::max() ? Label{} : message(best_code);
}
}
