# Batched Oblivious Transfer in the QROM

Research artifact for Peter Rindal, *Batched Oblivious Transfer in the QROM*, version 0.1.0. The [paper](output/pdf/qrom-ot.pdf) and its [LaTeX source](qrom-ot.tex) accompany the proofs and implementations.

| Construction | Formal result in this release | Implementation |
|---|---|---|
| Four-round Fiat-Shamir batch, 647,741 bytes (compact) | QROM reduction open | Primary batch benchmark with 3,200 checks and an independent receiving endpoint |
| Single-transfer echo | [Real/ideal acceptance bound](lean/EchoOT/InteractivePacked.lean), assuming the stated properties of the common-plaintext argument | C++ protocol with an external proof provider. The prototype uses an earlier parameter set. |
| 128-transfer reference batch, 768,770 bytes | [CSLib realization](lean-uc/EchoOT/BatchOTq/Final/Compact169.lean) and [per-corruption bounds](lean-uc/EchoOT/BatchOTq/Final/Batch169/CompactConcrete.lean) reducing to a single decisional module-LWE instance | Six-round C++ protocol and independent wire tests |
| 128-transfer soft-decoder batch, 647,525 bytes | [Paper proof](sections/ot-batch-compact.tex) and reproducible numerical certificate | Six-round C++ protocol with errors-and-erasures BCH decoding |

The reference batch theorem counts oracle operations in a session-local QROM with static corruption. The paper gives the runtime argument. The identifier `compact_mlwe` in Lean refers to the compressed-oracle simulator for the **768,770-byte** protocol.

## Reproduce the proofs

Check out tag `v0.1.0`. Install Git and [elan](https://github.com/leanprover/elan). The two Lake projects pin different Lean toolchains and dependencies. Run from the repository root on a machine with space for mathlib and CSLib build artifacts:

```sh
bash tools/check-lean.sh batch
bash tools/check-lean.sh echo
```

To fetch prebuilt mathlib dependencies first, run `lake exe cache get` inside the relevant Lake project. Each command builds the named theorem from source, prints its axioms, and checks the report. Lake reads the committed manifests. The batch uses Lean 4.37.0-rc1 and CSLib Frontier at `3274255652edb42d2b44e643354409411215837c`. The echo uses Lean 4.36.0-rc2 and CSLib Frontier at `7aaac2bcf2a2e3dd36726ce691d9975d2412ba71`. The C++ implementations are research prototypes. The formal theorems describe the protocol model.

## Build and test C++

Use Linux, CMake 3.20+, GCC or Clang with C++20, the OpenSSL 3 development headers, and GMP with 64-bit limbs.

```sh
cmake -S src/qrom_ot -B build -DCMAKE_BUILD_TYPE=Release -DQROM_OT_NATIVE=ON
cmake --build build -j4
ctest --test-dir build --output-on-failure
build/qrom_ot_bench batch 11
build/qrom_ot_bench batch-compact 11
```

Run the two benchmarks consecutively on an idle machine. See the [implementation notes and recorded measurements](src/qrom_ot/README.md) for the wire encodings, host, and benchmark methodology.

## Rebuild the paper and check the compact parameters

```sh
latexmk -pdf -halt-on-error -outdir=output/pdf qrom-ot.tex
python -m pip install numpy mpmath sympy
python tools/tune_batch_ot.py --verify-paper
```

The parameter check verifies packet lengths, hiding arithmetic, and an interval bound on honest decoding failure. The [lattice estimates](output/batch-ot-compact-lwe.jsonl) are heuristic work estimates.
