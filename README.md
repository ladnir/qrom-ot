# Batched Oblivious Transfer in the QROM

[Paper](output/pdf/qrom-ot.pdf) · [LaTeX](qrom-ot.tex) · [Lean proof guide](lean/README.md) · [C++ implementations](src/qrom_ot/README.md)

The main result is [`QromOT.regev_realizes_ot`](lean/QromOT/Theorem.lean).
It proves polynomial-time execution and computational quantum UC emulation
for a growing family of four-round batch OTs in the programmable global
QROM, assuming Gaussian decision LWE with quantum advice. The proof uses
CSLib's quantum UC machines, authenticated global setup and QPT certificates.

The proof covers the real protocol and the wrapped ideal OT for every
static corruption set. A general quantum composition theorem for this setup
is outside its scope.

| Artifact | Scope |
| --- | --- |
| [Main Lean project](lean) | Global emulation for the growing Regev family. |
| [Eight-way one-head OT](lean/QromOT/Grouped/EightFinal.lean) | Authenticated global execution bounds for 128 and 256 transfers, with QPT certification deferred. |
| [Fixed-profile reductions](lean/QromOT/Concrete/FSRealization.lean) | Reference and compact 128-transfer module-LWE profiles in the local QROM. |
| [Single-transfer echo](research/echo/EchoOT/InteractivePacked.lean) | Separate simulation bound conditional on the common-plaintext argument. |
| [Benchmarks](src/qrom_ot) | Research implementations and measurements. The Lean results apply to the protocol models. |

## Reproduce the Lean proof

Install Git and [elan](https://github.com/leanprover/elan). From the repository root, run

```sh
cd lean
lake exe cache get
lake build
```

This builds the main theorem with Lean 4.37.0.
[Upstream CSLib Frontier](https://github.com/cslib-community/cslib-frontier/commit/60b47f42d306cb2578c18612169fcba6fa7cfbf0)
provides the functionality syntax, authenticated global quantum UC and the
quantum realization definition. The [pinned support branch](https://github.com/ladnir/cslib-frontier/tree/7509af55b77cf452d8ae589fdfe4816f19b8bc25)
adds programmable oracles, extraction proofs and supporting lemmas.
The cache step is optional.

To build the full batch proof tree and audit its axioms, run
`bash tools/check-lean.sh` from the repository root. See the
[proof guide](lean/README.md) for native Lake commands and the
[research notes](research/README.md) for the separate echo check.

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
