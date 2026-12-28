#pragma once
#include "rows.hpp"
#include <cfloat>
#include <span>

#if defined(__AVX2__) && defined(__FMA__) && !defined(__FAST_MATH__) && LDBL_MANT_DIG >= 64 && DBL_MANT_DIG == 53 && FLT_RADIX == 2
#define QROM_OT_ROW_FFT 1
namespace qrom_ot::rows::fft {
using Noise = std::array<std::int16_t, degree>;
struct alignas(32) Spectrum {
    std::array<double, degree/2> re, im;
};
Spectrum transform_noise(const Noise& noise);
// Public/secret absolute bounds are 32718/66 or 21612/102 (eight-way).
// Return the centered integer convolution sum, before reduction modulo q.
void dot(const std::array<Spectrum,3>& noise, std::array<const Poly*,3> factors,
         std::span<std::int64_t> out);
}
#endif
