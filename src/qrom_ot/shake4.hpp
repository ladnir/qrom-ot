#pragma once

#if defined(__AVX2__)
#include <array>
#include <cstddef>
#include <cstdint>

namespace qrom_ot::detail {
// Four independent SHAKE256 calls on equal-length buffers.
void shake256x4(std::array<const std::uint8_t*,4> in, std::size_t in_bytes,
                std::array<std::uint8_t*,4> out, std::size_t out_bytes);
}
#endif
