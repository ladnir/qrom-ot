#pragma once
#include "rows.hpp"
#include <span>

namespace qrom_ot::rows::eight {
using Byte = std::uint8_t;
inline constexpr unsigned q=21613, length=308, head_bins=154;
inline constexpr int circle=308*q;
inline constexpr unsigned key_bytes=2765, head_bytes=931, hint_bytes=43;
using TailOffsets=std::array<std::array<std::uint16_t,length>,8>;
using Hint=std::array<Byte,hint_bytes>;
using Code=std::array<Byte,length>;
using Residues=std::array<int,length>;
using Head=std::array<Byte,head_bytes>;
struct Row {
    Head head;
    std::array<Hint,8> hints;
};
static_assert(sizeof(Row)==1275);
void write_key(std::span<Byte,key_bytes>,const Key&);
Key read_key(std::span<const Byte,key_bytes>);
Head pack_head(const HeadOffset&);
HeadOffset unpack_head(const Head&);
Code encode(const Label&);
Label decode(const Residues&);
Key keygen(const Matrix&,Secret&);
Row encrypt(const Matrix&,const std::array<Key,8>&,const HeadOffset&,
            const TailOffsets&,std::array<Label,8>& seeds);
Label decrypt(const Secret&,unsigned,const HeadOffset&,const TailOffsets&,const Row&);
}
