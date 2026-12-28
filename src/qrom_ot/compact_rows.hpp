#pragma once

#include "rows.hpp"
#include <span>

namespace qrom_ot::rows::compact {
inline constexpr unsigned q = 9901, length = 317, head_bins = 130, tail_bins = 6;
inline constexpr int scale = 390, circle = q * scale;
using Code = std::array<std::uint8_t,length>;
using Residues = std::array<int,length>; // scaled by lcm(130,6) and reduced mod circle
using TailOffsets = std::array<std::array<std::uint16_t,length>,2>;
using Packed = std::array<std::uint8_t,1104>;
struct Bins {
    HeadOffset head;
    std::array<Code,2> tail;
};
Code encode(const Label&);
Label decode(const Residues&);
Packed pack(const Bins&);
bool is_canonical(const Packed&);
Bins unpack(const Packed&);
// One little-endian 40-bit word per column of the three-polynomial key.
inline constexpr std::size_t key_bytes = 5 * degree;
void write_key(std::span<std::uint8_t,key_bytes>, const Key&);
Key read_key(std::span<const std::uint8_t,key_bytes>);
void write_offsets(std::span<std::uint8_t,1052>, const TailOffsets&);
TailOffsets read_offsets(std::span<const std::uint8_t,1052>);
Key keygen(const Matrix&, Secret&);
Packed encrypt(const Matrix&, const std::array<Key,2>&, const HeadOffset&,
               const TailOffsets&, const std::array<Label,2>&);
Label decrypt(const Secret&, unsigned, const HeadOffset&, const TailOffsets&, const Packed&);
}
