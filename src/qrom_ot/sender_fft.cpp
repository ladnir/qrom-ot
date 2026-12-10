#include "sender_fft.hpp"
#ifdef QROM_OT_ROW_FFT
#include <cmath>
#include <stdexcept>
#include <type_traits>
#include <immintrin.h>
#include <openssl/crypto.h>

namespace qrom_ot::rows::fft {
namespace {
constexpr unsigned n = degree/2;
static_assert(n == 256 && modulus == 65437);

// X^256 = i gives a real-algebra isomorphism with C[X]/(X^256-i).
// Multiplication by twist[j] then takes this to an ordinary cyclic FFT.
struct Roots {
    Spectrum twist;
    std::array<Spectrum,3> stage;
    Roots() {
        constexpr long double c = 0.99998117528260114265699043772856771617L;
        constexpr long double s = 0.00613588464915447535964023459037258092L;
        long double x = 1, y = 0;
        for (unsigned j = 0; j < n; ++j) {
            twist.re[j] = static_cast<double>(x);
            twist.im[j] = static_cast<double>(y);
            const long double u = x*c - y*s;
            y = y*c + x*s;
            x = u;
        }
        for (unsigned h = 1; h < n; h *= 4) {
            for (unsigned m = 1; m <= 3; ++m) for (unsigned j = 0; j < h; ++j) {
                const unsigned k = j * m * (n/h);
                double a = twist.re[k%n], b = twist.im[k%n];
                if (k >= 2*n) { a = -a; b = -b; }
                else if (k >= n) { double tmp = a; a = -b; b = tmp; }
                stage[m-1].re[h+j] = a;
                stage[m-1].im[h+j] = b;
            }
        }
    }
};
const Roots& roots() {
    static const Roots r;
    return r;
}

// Forward DIF and inverse DIT use the same base-four digit-reversed order.
template<unsigned H, bool Inverse>
void transform(Spectrum& a, const std::array<Spectrum,3>& w) {
    for (unsigned b = 0; b < n; b += 4*H) {
        for (unsigned j = 0; j < H; ++j) {
            const unsigned k = b+j;
            auto load = [&](unsigned s) {
                const double x = a.re[k+s*H], y = a.im[k+s*H];
                if constexpr (Inverse && H > 1) if (s) {
                    const double c = w[s-1].re[H+j], t = w[s-1].im[H+j];
                    return std::array{x*c+y*t, y*c-x*t};
                }
                return std::array{x,y};
            };
            auto store = [&](unsigned s, double x, double y) {
                if constexpr (!Inverse && H > 1) if (s) {
                    const double c = w[s-1].re[H+j], t = w[s-1].im[H+j];
                    a.re[k+s*H] = x*c-y*t; a.im[k+s*H] = y*c+x*t;
                    return;
                }
                a.re[k+s*H] = x; a.im[k+s*H] = y;
            };
            const auto [ar,ai] = load(0); const auto [br,bi] = load(1);
            const auto [cr,ci] = load(2); const auto [dr,di] = load(3);
            const double ur=ar+cr, ui=ai+ci, vr=br+dr, vi=bi+di;
            const double xr=ar-cr, xi=ai-ci;
            const double yr=Inverse ? bi-di : di-bi, yi=Inverse ? dr-br : br-dr;
            store(0,ur+vr,ui+vi); store(2,ur-vr,ui-vi);
            store(1,xr+yr,xi+yi); store(3,xr-yr,xi-yi);
        }
    }
    if constexpr (Inverse && 4*H < n) transform<4*H,true>(a,w);
    if constexpr (!Inverse && H > 1) transform<H/4,false>(a,w);
}

template<class P>
Spectrum forward(const P& p, const Roots& r) {
    auto coefficient = [](auto value) {
        int v = value;
        if constexpr (std::is_same_v<P, Poly>) v -= (v > modulus/2) * modulus;
        return double(v);
    };
    Spectrum a;
    for (unsigned j = 0; j < n; ++j) {
        const auto x = coefficient(p[j]), y = coefficient(p[n+j]);
        a.re[j] = x*r.twist.re[j] - y*r.twist.im[j];
        a.im[j] = y*r.twist.re[j] + x*r.twist.im[j];
    }
    transform<n/4,false>(a,r.stage);
    return a;
}
}

Spectrum transform_noise(const Noise& noise) { return forward(noise,roots()); }

void dot(const std::array<Spectrum,3>& noise, std::array<const Poly*,3> factors,
         std::span<std::int64_t> out) {
    if (out.size() < n || out.size() > degree) throw std::invalid_argument("invalid product width");
    const auto& r = roots();
    Spectrum sum{};
    for (unsigned k = 0; k < 3; ++k) {
        const Spectrum f = forward(*factors[k],r);
        for (unsigned j = 0; j < n; ++j) {
            sum.re[j] += f.re[j]*noise[k].re[j] - f.im[j]*noise[k].im[j];
            sum.im[j] += f.re[j]*noise[k].im[j] + f.im[j]*noise[k].re[j];
        }
    }
    transform<1,true>(sum,r.stage);
    // Every requested coefficient is within 0.2 of its exact integer.
    // See the error bound in README.md. Round independently of the caller's
    // floating-point rounding mode.
    auto recover = [&]<bool Imaginary>(unsigned width, std::int64_t* dst) {
        unsigned j = 0;
        const auto bias = _mm256_set1_pd(0x1.8p52);
        for (; j+4 <= width; j+=4) {
            const auto x = _mm256_load_pd(sum.re.data()+j), y = _mm256_load_pd(sum.im.data()+j);
            const auto c = _mm256_load_pd(r.twist.re.data()+j), s = _mm256_load_pd(r.twist.im.data()+j);
            const auto v = Imaginary ? _mm256_fmsub_pd(y,c,_mm256_mul_pd(x,s))
                                     : _mm256_fmadd_pd(x,c,_mm256_mul_pd(y,s));
            const auto z = _mm256_round_pd(_mm256_mul_pd(v,_mm256_set1_pd(1.0/n)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
            // At this exponent the mantissa counts in units of one. Adding
            // the already integral z is exact even under directed rounding.
            const auto bits = _mm256_castpd_si256(_mm256_add_pd(bias,z));
            _mm256_storeu_si256(reinterpret_cast<__m256i*>(dst+j),_mm256_sub_epi64(bits,_mm256_castpd_si256(bias)));
        }
        return j;
    };
    recover.template operator()<false>(n,out.data());
    const unsigned high = static_cast<unsigned>(out.size()-n);
    for (unsigned j = recover.template operator()<true>(high,out.data()+n); j < high; ++j)
        out[n+j] = std::llround((sum.im[j]*r.twist.re[j] - sum.re[j]*r.twist.im[j]) / n);
    OPENSSL_cleanse(&sum,sizeof(sum));
}
}
#endif
