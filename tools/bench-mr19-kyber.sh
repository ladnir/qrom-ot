#!/usr/bin/env bash
# Arguments: local libOTe git checkout, logical CPU, destination CSV.
set -euo pipefail
src=$(realpath "$1")
cpu=$2
out=$(realpath -m "$3")
bench=$(realpath "$(dirname "$0")/bench-mr19-kyber.c")
tmp=$(mktemp -d)
git -C "$src" archive d26929c98c6ef56e8e4f99b249de0136b4e9fd24 thirdparty/KyberOT | tar -x -C "$tmp"
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp/thirdparty/KyberOT"
cc -O3 -march=native -fno-pie -no-pie -I. "$bench" KyberOT.c indcpa.c poly.c polyvec.c polyvec_pointwise_acc.s fips202.c reduce.c cbdeta4.s cbdref.c precomp.c verify.c consts.c genmatrix.c fips202x4.c keccak4x/KeccakP-1600-times4-SIMD256.c ntt.s invntt.s randombytes.c -o bench
taskset -c "$cpu" ./bench > "$tmp/result.csv"
cp "$tmp/result.csv" "$out"
