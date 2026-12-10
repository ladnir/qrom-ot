#pragma once

#include <array>
#include <cstddef>
#include <cstdint>

namespace qrom_ot::rows {

inline constexpr std::size_t degree = 512;
inline constexpr std::uint16_t modulus = 65437;
inline constexpr std::size_t code_bits = 281;

using Poly = std::array<std::uint16_t, degree>;
using Key = std::array<Poly, 3>;
using Matrix = std::array<std::array<Poly, 2>, 3>;
using Secret = std::array<std::array<std::int8_t, degree>, 2>;
using HeadOffset = std::array<Poly, 2>;
using TailOffsets = std::array<std::array<std::uint16_t, code_bits>, 2>;
using Label = std::array<std::uint8_t, 34>;
using Packed = std::array<std::uint8_t, 1298>;

struct Bins {
    std::array<Poly, 2> head;
    std::array<std::array<std::uint8_t, code_bits>, 2> tail;
};

// Coefficients of public ring elements and offsets are canonical (0..65436).
Key keygen(const Matrix& matrix, Secret& secret);
Packed encrypt(const Matrix& matrix, const std::array<Key, 2>& keys,
               const HeadOffset& head_offset, const TailOffsets& tail_offsets,
               const std::array<Label, 2>& labels);
Label decrypt(const Secret& secret, unsigned branch, const HeadOffset& head_offset,
              const TailOffsets& tail_offsets, const Packed& ciphertext);

// Bin zero is the least significant mixed-radix digit. pack and unpack reject
// out-of-range input with std::invalid_argument.
Packed pack(const Bins& bins);
Bins unpack(const Packed& ciphertext);
bool is_canonical(const Packed& ciphertext);

} // namespace qrom_ot::rows
