# Lean proof guide

The public entry point is [QromOT.lean](QromOT.lean).

```lean
import QromOT

#check @QromOT.regev_realizes_ot
#print axioms QromOT.regev_realizes_ot
#check @QromOT.regev_realizes_four_way_ot
#print axioms QromOT.regev_realizes_four_way_ot
#check @QromOT.regev_realizes_four_way_ot_real
```

For security parameter `k`, the theorem covers `k + 1` chosen transfers of
`k + 1` bits. Its cryptographic hypothesis is Gaussian decision LWE against
quantum algorithms with independent quantum advice. Its conclusion uses CSLib's
`Computational.Global.Realizes`, written `QuantumUC.Realizes` here. It combines
an honest-party QPT certificate with `Computational.Global.EmulatesOn` for
the real batch protocol and the wrapped ideal OT. The wrapper forwards programming
requests with the ideal functionality's authenticated session identity.

`QromOT.regev_realizes_four_way_ot` gives the same two conclusions for the
grouped four-way protocol on the same control interface, under the same
assumption. Its [statement](QromOT/Grouped/Certified/Theorem.lean) is about the
elementary real family `realL`, the lowered `(encoding k).real`, just as the binary
theorem is about `CertifiedRealExec.lowerProtocol`. Its execution law equals
that of the unlowered protocol (`run_realL`), so
`QromOT.regev_realizes_four_way_ot_real` states the emulation for the unlowered
`real` as well. The certificate is only for `realL`: the reads of `real` apply
a constant-XOR gate wider than a certificate's gates may be.

Notes on the four-way proof:

- Each key-comparison test is discharged through
  [`Reduces`](QromOT/Grouped/Certified/Reduces.lean): its Gaussian
  decision-LWE advantage is dominated, up to a negligible term, by that of a
  QPT word test with polynomial advice, which is what the assumption consumes.
  It does not go through `TestTime`/`Implemented`, and
  `gaussian_execution` is not used.
- `Shape.Encoding.finite` (`Resolve.lean`) now also needs
  `[∀ x, Nonempty (S.Value x)]`, for its explicit answer decoder.
- `Shape.binary` still orders its checks by `Fintype.equivFin` (choice). It is
  noncomputable, and the binary theorem does not use it.

## Reading the proof

| Question | Start here |
| --- | --- |
| What is the exact statement? | [Theorem](QromOT/Theorem.lean) fixes the control interface. [GlobalSecurity](QromOT/Regev/GlobalSecurity.lean) proves `gaussian_global_ot` for general control interfaces with polynomial reply bounds. |
| Which messages are exchanged? | [Params](QromOT/Protocol/Params.lean) and [FiatShamir](QromOT/Protocol/FiatShamir.lean) give the types and check equations. [FiatShamirProtocol](QromOT/Protocol/FiatShamirProtocol.lean) gives the single-session machines. |
| How is global access enforced? | [Layout](QromOT/Global/Authenticated/Layout.lean), [Forward](QromOT/Global/Authenticated/Forward.lean) and [OT](QromOT/Global/Authenticated/OT.lean) connect the machines to the shared oracle and the authenticated ideal wrapper. |
| Where do the security bounds come from? | [Security](QromOT/Security) contains the hybrids, including the receiver freshness proof and the adaptive Fiat–Shamir analysis. [Algebra](QromOT/Algebra) contains their algebraic ingredients. |
| Where are the costs proved? | [Efficiency](QromOT/Efficiency) builds the honest execution, simulator and tests. [GlobalOT](QromOT/Efficiency/Execution/GlobalOT.lean) assembles the computational emulation. Query counts and polynomial running time have separate proofs. |
| How is the family instantiated? | [Gaussian](QromOT/Regev/Gaussian.lean), [sampling](QromOT/Regev/Sampling/Assembly.lean) and [negligibility](QromOT/Regev/Bounds/Negligibility.lean) relate finite-tape execution to the Gaussian assumption. |

## Building

Use the toolchain selected by `lean-toolchain`. From this directory, run
`lake exe cache get` to fetch available dependency artifacts and `lake build`
to build the main result. The manifest pins all sources. No sibling
checkout or path override is required.

For the full check, run

```sh
lake build Checks
lake env lean -DwarningAsError=true Verify.lean
```

[Checks](Checks.lean) imports the public theorem, the grouped and fixed-profile
reductions, and auxiliary lemmas outside those dependency trees.
[Verify](Verify.lean) audits every imported OT and CSLib Frontier declaration,
including generated and private declarations. It rejects axioms other than
`propext`, `Classical.choice` and `Quot.sound`, checks the public signature
at a word-valued session identifier and prints selected axiom reports.

## Binary and four-way batch OT

```lean
import QromOT.Grouped
open QromOT.BatchOT.Grouped.Shape.Encoding

#check @binary_reduction
#check @four_reduction
#check @benchmark_reduction
#print Reduction
#print loss
```

Both [instances](QromOT/Grouped/Instances.lean) use the same four-round
[protocol](QromOT/Grouped/Protocol.lean) and [authenticated global
execution](QromOT/Grouped/Native.lean). The [four-way layout](QromOT/Grouped/Shape.lean)
pairs two raw binary coordinates per group and pairs the pad coordinates.
The application still receives ordinary chosen binary transfers.

[Reduction](QromOT/Grouped/Security.lean) fixes one simulator per adversary
before quantifying over the static corruption set, environment and input.
Its loss bounds the difference in output probabilities for those executions.
The cap `Q` counts public oracle evaluations by the adversary and environment,
including coherent queries across sessions. The key terms are advantages
of the actual tests derived from this context. Running time `T` is separate.
These generic reductions supply no QPT certificates for these tests or the
simulator. For the four-way Gaussian family the certified proof does (see
`QromOT.regev_realizes_four_way_ot`).

The generic reductions take the encryption law, row hiding, two-tail replacement,
soundness and [dimension conditions](QromOT/Grouped/Parameters.lean) as
hypotheses. [Decoding.decoding_bound](QromOT/Grouped/Decryption.lean)
bounds the honest decoding term by the original batch failure bound given
the specified key and encryption laws and valid packet formats. The
binary theorem at the top of this guide also covers efficiency.

### Growing four-way Gaussian LWE family

The efficiency proofs are complete in
[`QromOT.regev_realizes_four_way_ot`](QromOT/Grouped/Certified/Theorem.lean). See the
[QPT certificate handoff](FOUR-WAY-QPT.md) for its structure.

```lean
open QromOT.BatchOT.Grouped.Lattice
#check @gaussian_reduction
#check @gaussian_execution
#print TestTime
#print Implemented
```

At security parameter `k ≥ 2`, [the family](QromOT/Grouped/LatticeParams.lean)
uses `k + 1` groups, `2(k + 1)` raw bits and `k + 1` output OTs. Each group
uses one public matrix and two independently randomized ciphertext heads.
[Soundness](QromOT/Grouped/LatticeSound.lean) and
[decoding](QromOT/Grouped/LatticeReduction.lean) give zero honest decoding
error. The conditional leftover-hash estimate gives
`τ = (3k + 7) / 2^(2(k + 1))` for every matrix and fixed sibling key.

[gaussian_reduction](QromOT/Grouped/LatticeGlobal.lean) bounds the actual
authenticated global executions for every joint caller with query cap `Q`.
The key comparison uses three column tests for a corrupt sender, two for
honest parties and none for a corrupt receiver. Each column costs at most
`(k + 1) × (Adv_LWE + samples(k) × samplerError(k))`.
[The test](QromOT/Grouped/LatticeKey.lean) receives one ordinary CSLib
decision-LWE word. Its fixed row context has polynomial length. The test
samples the other sessions' oracle table and the protocol tapes internally.

[gaussian_execution](QromOT/Grouped/LatticeExecution.lean) proves negligible
distinguishing advantage under CSLib's quantum-advice Gaussian decision-LWE
assumption, a polynomial joint query bound and [TestTime](QromOT/Grouped/LatticeExecution.lean).
The last condition requires [uniform QPT implementations](QromOT/Grouped/LatticeAdvice.lean) of the derived word
tests with polynomial classical and quantum advice. The certified four-way theorem
does not need this condition: it bounds the test advantages through `Reduces`
and certifies the simulator's running time.
[The non-lattice terms](QromOT/Grouped/LatticeResidual.lean) are negligible for
every polynomial query cap independently of that timing work.

### Four-way benchmark bounds

[benchmark_reduction](QromOT/Grouped/ProfileReduction.lean) specializes the
global bound to both [parameter sets](QromOT/Grouped/FourProfile.lean).
It derives the [Fiat–Shamir counts](QromOT/Grouped/Benchmark.lean) from
the dimensions, with a 272-bit challenge and 416-bit digests.

| Profile | Transfers | Groups | Packed words | Checks | Output seed |
| --- | ---: | ---: | ---: | ---: | ---: |
| `.ot128` | 128 | 96 | 3 | 3,456 | 16 bytes |
| `.ot256` | 256 | 160 | 5 | 4,864 | 32 bytes |

For both sizes the correction term is bounded by `2^(-213/5)` with 64 extra
bits. The [passing slots](QromOT/Grouped/WalshPass.lean) form a product of
subsets of two-bit words intersected with parity constraints. Their
[Walsh mass](QromOT/Grouped/WalshLocal.lean) at exponent 20/13 is at most
one. [Extraction](QromOT/Grouped/WalshHash.lean) uses the
[rank bound](QromOT/Grouped/DualRank.lean) from `OutputFamily`.
[FieldOutput](QromOT/Grouped/FieldOutput.lean) constructs such families
using two or four uniform words over the benchmark field.

The Fiat–Shamir term is `((2Q + 1)^2 + 2) / 2^252`. The sender bound also
includes the correction term, the oracle programming term and the actual
key-test advantages. With 72-byte address pads and at most `2^80` joint
public queries, `benchmark_sender_at_cap` bounds the sum of the three
non-key terms by `2^(-42)`. The fixed module-lattice encryption profiles and C++ code
remain separate from the growing Gaussian LWE proof above.

## Fixed profiles

`lake build QromOT.Concrete` builds the four-round module-LWE reductions
for the reference and compact 128-transfer profiles. Their statements are in
[FSRealization](QromOT/Concrete/FSRealization.lean). These reductions use
the session-local experiment and count calls. They share supporting lemmas
with the growing family. The global theorem uses the Regev family.
Neither verification certifies the C++ implementation or assigns a concrete
security level to its benchmark profiles.
