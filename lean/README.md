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
The audit shares Lean's dependency cache across declarations in a single run.
It fails if a dependency cannot be resolved or a selected declaration falls
outside the audited modules.

For a local edit, build the affected module first, for example
`lake build QromOT.Algebra.OutputMap`. Run the two commands above for the
full check. `Checks` already imports the main theorem, so a separate
`lake build QromOT` is unnecessary. Keep `.lake` between runs so that
Lake can reuse unchanged proofs.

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

### Eight-way OT with one head

Start with [one_head_bound](QromOT/Grouped/EightFinal.lean).
It covers 128 transfers in 65 groups and 256 transfers in 108 groups.
Let `Q` bound the joint public oracle queries of the adversary and
environment. Choose any `W` with `max(4, Q) ≤ W ≤ 2^128` and write
`x = W / 2^128`. Adding the lattice terms and the additional loss
in each row bounds the real-versus-ideal distinguishing advantage.

| Corrupt parties | Lattice terms | Additional loss |
| --- | --- | --- |
| Neither | Two tests | `x/16 + 2^(-43)` |
| Sender | Seven tests | `2x² + 2^(-40)` |
| Receiver | None | `x/15` |
| Both | None | Zero |

[one_head_shared](QromOT/Grouped/EightSharedTheorem.lean) gives the
unsimplified expressions for arbitrary query counts and clipping thresholds.
The two schedules use 325 and 540 samples, respectively, from a rank-two
module-LWE challenge with one uniform secret and ternary errors. Each
decision test receives one such challenge. [Pivot.gap_eq](QromOT/Grouped/EightPivotLaw.lean)
divides the resulting advantage by the exact probability that every
two-by-two pivot is invertible. [Pivot.pivot_fraction](QromOT/Grouped/EightPivot.lean)
counts invertible matrices over the two residue fields. The intermediate
[one_head_ot, one_head_128 and one_head_256](QromOT/Grouped/EightTheorem.lean)
use independent keys directly.
The [reduction](QromOT/Grouped/EightSecurity.lean) chooses one simulator for
each real adversary before quantifying over the static corruption set,
environment, input, query budget and positive clipping threshold. It bounds
the difference in acceptance probabilities of the two authenticated global
executions. The bound applies to any finite encoding of the specified ports.
An [example encoding](QromOT/Grouped/EightInhabited.lean) uses finite ranks.

[Eight.Protocol.run_correct](QromOT/Grouped/EightProtocol.lean) proves correctness
of four messages given recovery of the selected seeds, an odd sender difference
and an even tweak. The sender derives its base from the zero branch of the
first packet. The packet omits the zero mask. In the same file, `extract`
recovers the choices from a correctly formed correction when the tweak cancels
the difference. It assumes the receiver used the specified label computation.

#### Hiding one discarded seed

* [Ring.rare](QromOT/Grouped/EightExceptional.lean) bounds the fraction of exceptional
  matrices, multiplied by 108, by 2⁻⁴⁹³⁰. [Ring.on_collision](QromOT/Grouped/EightHead.lean)
  derives balanced products from equal rounded heads on every other matrix.
* [Ring.one_head](QromOT/Grouped/EightSampler.lean) fixes all seven sibling inputs.
  Averaged over the remaining key and offset, the squared distance between
  the observed view with its discarded seed and the same view with a fresh
  uniform seed is at most 2⁻⁴³¹. The view includes all eight hints and
  the retained seed. The proof uses the two-uniform difference law and
  independent rounding on the two copies in the collision calculation.
  [Ring.adaptive](QromOT/Grouped/EightAdaptive.lean) pays a factor of seven
  in this second moment for key-dependent selection among retained branches.
* [MarginalCoupling.exists_uniform_marginals](QromOT/Grouped/MarginalCoupling.lean)
  preserves the view and allows correlated seeds. [SaltedMasks.comparison](QromOT/Grouped/SaltedMasks.lean)
  detaches the joint pad reads, applies [MaskTranslation.middle](QromOT/Grouped/MaskTranslation.lean),
  and restores the reads. It accounts separately for coherent queries
  before and after the first packet. [Eight.respond_eq](QromOT/Grouped/SaltedEight.lean)
  relates the split oracle computation to the joint sampler.

#### Other checked bounds

[Walsh.eight_mass](QromOT/Grouped/WalshEight.lean) gives the exponent 12/7.
[EightCounts.suffix](QromOT/Grouped/EightCorrection.lean) proves the 2⁻⁴⁰
correction bound for 65 groups at 128 transfers and 108 at 256.
[EightCounts.rate](QromOT/Grouped/EightCounts.lean) supplies the bad-slice
count for the corresponding check schedules under the indicated dimensions.
The 107-group refinement remains separate.

[Fallback.trials_bound](QromOT/Grouped/Fallback.lean) caps the fallback at
30,260 trials. [Fallback.failure](QromOT/Grouped/Decision.lean) reduces failure
to a list miss or a competing support, assuming distance nine and correct
radius-four decoding. [Fallback.probability](QromOT/Grouped/ListMiss.lean)
bounds misses using expected subset counts.

[Ring.batch](QromOT/Grouped/EightFair.lean) bounds the statistical error
of sampling the sender's per-group tapes and rounding coins by modular
reduction of 33,200 fair bits per group. The error is at most 2⁻²⁸² over
up to 108 groups. The bound holds for any enumeration of the coin space.

#### Authenticated execution

[EightNative](QromOT/Grouped/EightNative.lean) defines the real protocol and
the wrapped ideal OT. [EightExecution](QromOT/Grouped/EightExecution.lean) and
[EightIdealExecution](QromOT/Grouped/EightIdealExecution.lean) give exact
execution laws for CSLib's `Quantum.GlobalPort.exec`. They keep the joint
adversary and environment, their initial quantum state, and their access to
the shared oracle. The sender saves the labels derived from the first packet
so a later mailbox update cannot change the payload.

* [Trace.bound](QromOT/Grouped/EightBudget.lean) bounds honest internal
  oracle reads by `38g + 3j + 3n + 12` for g groups, j checks and n OTs
  over an entire session. Repeated commands cannot reset the budget.
* [Both.exactExecution](QromOT/Grouped/EightBoth.lean) gives equality of
  output distributions when both parties are corrupt.
* [Honest.honest_reduction](QromOT/Grouped/EightHonestReduction.lean) bounds
  the honest gap by two decoding charges and the advantage of distinguishing
  the public transcript on real inputs from the transcript on zero inputs.
* [Transcript.receiver_reduction](QromOT/Grouped/EightShared.lean) rewrites
  both corrupt-receiver games on shared coins. The simulator programs the
  digest at the response and uses only the selected ideal outputs. A late
  offer can complete a pending transfer.
* [Transcript.receiver_bound](QromOT/Grouped/EightProgramming.lean) charges
  at most 4Q / 2²⁸⁸ to programming the digest with a fresh 576-bit nonce.
  Q bounds global oracle evaluations by the joint caller. It includes
  superposition queries before the first packet. This is a query bound.
  The running time T is a separate obligation.
* [LateSlots.receiver_mask_only](QromOT/Grouped/EightSlotLift.lean) bounds
  the unused check tags and unselected outputs together. The correction
  can depend on the observed tags. Both tables use the same hidden
  difference, so the proof charges for finding that difference only once.
  The additional loss is at most 8Q / 2¹³⁶ + 2Q / √(2²⁷¹).
* [MaskGame.middle](QromOT/Grouped/EightMaskLift.lean) proves exact equality
  after replacing the discarded pads by independent vectors. The retained
  digit can depend on the packet. The equality covers the entire payload
  function and the digest write. [MaskGame.receiver_pad_bound](QromOT/Grouped/EightMaskLift.lean)
  leaves the two comparisons between real and independent pads explicit.
* [Stop.receiver_of_suffix](QromOT/Grouped/EightReceiverSuffix.lean) gives
  a direct alternative for applying the joint mask bound. It delays the
  nonce-indexed pad and shift tables until the first response. The total
  receiver bound, including digest programming, is
  8Q / 2²⁸⁸ + 8Q / 2¹³⁶ + 2Q / √(2²⁷¹) plus the expected mask loss.
  [Stop.splice and Stop.residual](QromOT/Grouped/EightStop.lean) preserve
  the continuation, the entangled reference, and its query budget.
  The expectation uses the first packet in the delayed execution. A run
  that never reaches a first response contributes zero to this expectation.
* [Stop.receiver_fair](QromOT/Grouped/EightReceiverBound.lean) discharges
  that expectation for the 33,200-bit sampler and at most 108 groups.
  [Stop.at_packet](QromOT/Grouped/EightPadLift.lean) applies the joint pad
  comparison to the actual continuation. [Stop.view_local](QromOT/Grouped/EightPacketLocal.lean)
  bounds the first packet's dependence on the oracle by the joint caller's
  query budget. [Stop.worst_square](QromOT/Grouped/EightShiftScore.lean)
  averages the fresh shift and charges seven possible retained digits.
  [Stop.packet_tail](QromOT/Grouped/EightPacketTail.lean) then applies the
  quantum fresh-pair bound. The theorem holds for any positive clipping
  threshold. Its query count does not bound the caller's running time.
* [Lattice.sender_mlwe and Lattice.honest_mlwe](QromOT/Grouped/EightLatticeLive.lean)
  express the key changes using explicit decision tests. The corrupt-sender
  proof replaces the seven unselected keys. Each honest endpoint needs one
  test. The [challenge](QromOT/Grouped/EightLattice.lean) samples an independent
  matrix per group. Each secret and error coefficient has probabilities
  (3, 26, 3) / 32 on (−1, 0, 1). Each test includes the caller's initial
  state and samples the surrounding oracle. The test costs remain open.
* [BCH.decoder_bound](QromOT/Grouped/EightDecodeLive.lean) bounds the honest
  execution's decoding error by the number of groups times the sum of
  the expected witness count and 2⁻²⁸⁹ for the coin sampler.
  [The single-group law](QromOT/Grouped/EightDecodeBatch.lean) follows
  from the receiver's actual tapes and the shared oracle. The group errors
  may be dependent. The [decoder](QromOT/Grouped/EightDecode.lean) uses the
  shortened [308, 272] BCH code and a finite specification of radius-four
  decoding. The [witnesses](QromOT/Grouped/EightDecodeCount.lean) account for
  list misses, competing supports of sizes 9 through 18 and bad 19-subsets.
* [Lattice.sender_bound](QromOT/Grouped/EightSenderBound.lean) compares
  the corrupt-sender executions under the two check schedules. It charges
  the seven key tests, ((2Q + 1)² + 2) / 2²⁵⁷, (99/100) 2⁻⁴⁰ and 2Q / 2²⁸⁸.
  The [write comparison](QromOT/Grouped/EightWriteLoss.lean) includes
  caller queries before the simulator changes the shared oracle.
  The [check bound](QromOT/Grouped/EightSchedules.lean) uses an injective
  field packing and a systematic output family with the stated rank bound.
  [The two schedules](QromOT/Grouped/EightProfile.lean) instantiate these
  requirements for 65 groups with 128 outputs and 108 groups with 256
  outputs. The proof chooses a field basis and distinct evaluation points
  abstractly. Equivalence to a specific serializer is a separate question.

* [PublicRun.public_gap](QromOT/Grouped/EightPublicGame.lean) bounds the
  honest transcript comparison after the key changes. The proof
  [removes the choices](QromOT/Grouped/EightPublicCorrection.lean) by
  translating the raw digits and [detaches the pads](QromOT/Grouped/EightPublicDetach.lean).
  It [changes variables](QromOT/Grouped/EightPublicMiddle.lean) to a
  uniform base and seven masks. The oracle comparison includes the
  environment's earlier queries and its final observation.

#### Scope of the bound

The honest loss accounts for both endpoints. The intermediate theorem
[one_head_concrete](QromOT/Grouped/EightConcrete.lean) retains a term
`2g D + 2^(-201)`, where `g` counts groups and
`D` is [BCH.noiseMean](QromOT/Grouped/EightResidualLaw.lean), an upper
bound on the expected single-group witness count. The proof
[undoes the reliability permutation](QromOT/Grouped/EightPhysical.lean),
[cancels the public matrix](QromOT/Grouped/EightCancel.lean) and
[bounds circular distances by integer errors](QromOT/Grouped/EightUnwrap.lean).
The expectation uses independent uniforms for the key tape, sender tape,
head and tail coins, and rounding residues. Errors at different positions
still share polynomial products. [Moment.core_bound](QromOT/Grouped/EightBlockMGF.lean)
handles these products jointly. [Moment.support_bound](QromOT/Grouped/EightTailMGF.lean)
incorporates the offsets and [Moment.sign_bound](QromOT/Grouped/EightSignMoment.lean)
bounds the average over signs.

[BCH.spectrum](QromOT/Grouped/EightSpectrum.lean) decomposes `D` into
six list-miss counts, ten competing-codeword counts and one count of
19-subsets. [BCH.packing](QromOT/Grouped/EightPacking.lean) bounds the
number of eligible code supports even after some positions are fixed.
[Runs.cover_bound](QromOT/Grouped/EightRunCover.lean) and
[Moment.bucket_bound](QromOT/Grouped/EightBins.lean) group the supports
by overlap. [Calc.certified](QromOT/Grouped/EightCertCost.lean) reduces
each estimate to integer arithmetic. The Lean kernel checks all
[17 certificates](QromOT/Grouped/EightCertTable.lean) with `decide +kernel`.
[BCH.decoder_rate](QromOT/Grouped/EightFinal.lean) then proves
`2g D + 2^(-201) ≤ 2^(-43)` for every `g ≤ 108`.

Lean verifies the checked-in table without Python. To regenerate the
table, run `python -B ../output/generate-eight-certificates.py` from
this directory. For an independent interval calculation, run
`python -B ../output/check-eight-list.py`.

QPT requires efficient encodings, timed sampling, a costed decoder and
certificates for the machines and reductions. These fixed dimensions do
not give a growing security family. The four-way theorem below is separate.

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
