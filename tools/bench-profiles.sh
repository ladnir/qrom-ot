#!/usr/bin/env bash
# Build using the pinned BLAKE3 dependency and run the four batch modes serially.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cpu=$1
build=$2
dest=$3
mkdir -p "$dest"
shift 3
cmake -S "$root/src/qrom_ot" -B "$build" -DCMAKE_BUILD_TYPE=Release -DQROM_OT_NATIVE=ON -DBUILD_TESTING=OFF "$@" >&2
cmake --build "$build" --target qrom_ot_bench -j4 >&2
for mode in batch batch-interactive batch-compact batch-compact-interactive; do
    taskset -c "$cpu" "$build/qrom_ot_bench" "$mode" 33 > "$dest/$mode.csv"
done
