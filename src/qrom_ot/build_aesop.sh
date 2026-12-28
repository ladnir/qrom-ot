#!/usr/bin/env bash
# Build independently of the main library. See README.md for pinned inputs.
set -euo pipefail
src=$(realpath "$(dirname "$0")")
kyber=$(realpath "${1:?path to pq-crystals/kyber}")/avx2
build=$(realpath "${2:?configured qrom_ot build with BLAKE3}")
obj="$build/aesop"
mkdir -p "$obj"
cd "$obj"
flags=(-O3 -DNDEBUG -march=native -DKYBER_K=2 -I"$kyber")
cc "${flags[@]}" -c "$kyber"/{indcpa,polyvec,poly,consts,rejsample,cbd,verify,fips202,fips202x4,symmetric-shake}.c \
    "$kyber"/{fq,shuffle,ntt,invntt,basemul}.S "$kyber"/keccak4x/KeccakP-1600-times4-SIMD256.c
g++ "${flags[@]}" -std=c++20 -Wall -Wextra -I"$build/_deps/blake3_ref-src/c" \
    "$src/bench_aesop.cpp" {indcpa,polyvec,poly,consts,rejsample,cbd,verify,fips202,fips202x4,symmetric-shake}.o \
    {fq,shuffle,ntt,invntt,basemul,KeccakP-1600-times4-SIMD256}.o \
    "$build/_deps/blake3_ref-build/libblake3.a" -lcrypto -Wl,-z,noexecstack -o bench_aesop
