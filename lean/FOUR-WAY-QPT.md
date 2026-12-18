# Four-way OT handoff for QPT certificates

Start from proof commit `37f43aa4ca9a01c1a1ed5b489d3831420f76f1f0`. Work in
`lean/` with the [pinned dependencies](lake-manifest.json). The growing
four-way family uses Gaussian Regev encryption. The fixed C++ benchmark
profiles use module lattices and have a separate proof obligation.

## Target

Give four-way OT the same public guarantee as the [binary theorem](QromOT/Theorem.lean).
For the authenticated global programmable oracle, prove an honest-party
`DepQPTCertificate` and CSLib's `Computational.Global.EmulatesOn` with
`Profile.all` on both sides. For every eligible adversary, choose one eligible
simulator before quantifying over the static corruption set, environment
and auxiliary input. Prove that admitted environments carry over to the ideal
execution and that the output distributions are computationally close.

Use [gaussian_global_ot](QromOT/Regev/GlobalSecurity.lean) as the model for
the general control interface. It bounds the lengths of control replies.
Specialize the interface in the public theorem so that Gaussian decision
LWE against QPT algorithms with independent quantum advice is the sole
cryptographic assumption. This task concerns direct emulation. A general
quantum composition theorem is separate.

## Checked starting point

```lean
import QromOT.Grouped
open QromOT.BatchOT.Grouped.Lattice

#check @gaussian_reduction
#check @gaussian_execution
#print actualTests
#print TestTime
#print Implemented
```

* [gaussian_reduction](QromOT/Grouped/LatticeGlobal.lean) bounds the actual
  real and ideal `Quantum.GlobalPort.exec` probabilities at each `k ≥ 2`.
  It allows arbitrary callers within the joint query bound. The loss is a
  sum of column charges and an explicit residual. The encryption laws,
  fixed-sibling row hiding and zero decoding error are proved.
* [gaussian_execution](QromOT/Grouped/LatticeExecution.lean) proves negligible
  distance assuming Gaussian decision LWE, a polynomial joint query cap,
  a proof that the joint caller respects it, and `TestTime` for the actual
  tests. [The residual proof](QromOT/Grouped/LatticeResidual.lean) is complete.
  The simulator is exactly [Encoding.simulator](QromOT/Grouped/Simulator.lean).
  Its running time remains to be certified.
* The corrupt-sender case uses three tests, the honest case two, and the
  other cases none. `slotTest` fills unused positions with a constant false
  test. Each column charge is `(k + 1) × (Adv_LWE + sampling)`.
  [column_bound](QromOT/Grouped/LatticeKey.lean) reduces one column to one
  ordinary CSLib augmented matrix encoded as a bit string.

**Keep Q and T separate.** Q counts public oracle evaluations made jointly
by the adversary and environment. Derive it from their eligibility. T pays
for the entire reduction, including initialization, internal oracle reads,
coherent evaluation, controller steps and the caller. Bound internal reads
separately when sizing the oracle simulation. A call cap alone allows
arbitrary local computation.

## First milestone — certify the challenge input

Start with a single slot and an arbitrary fixed family of row contexts.
[Implemented](QromOT/Grouped/LatticeAdvice.lean) requires one uniform
`IsQPTWithAdvice` program for the family with polynomial-length classical
advice and challenge-independent quantum advice. Its output distribution
must equal the specified game on **every** input word, including words
outside the LWE distribution.

1. Encode `Context k` as an index and `k + 1` slots, each holding a matrix
   and a public key. `context_bits` and `context_polynomial` bound size.
   Supply an explicit packing and polynomial-time lookup algorithm.
   [context](QromOT/Grouped/LatticeCharge.lean) uses choice. The selected
   index and rows may be classical advice fixed before the challenge.
2. Prove a uniform evaluator for
   `assemble k (Function.update c.2 c.1 (unpack k x))`. Reuse
   [rematrix_ppt and rekey_ppt](QromOT/Regev/Unpack.lean). Follow the
   existing total definition of `unpack` for short and long words.
3. Compose this evaluator with an efficient column test and prove
   `Implemented` for its `wordTest`. Start with the constant false slot as
   a sanity check. Then connect one actual corrupt-sender slot, including
   its oracle simulation, before replicating the proof across slots.

## Work that can proceed in parallel

### Encode the grouped protocol and its oracle

Build concrete word codecs for [shape](QromOT/Grouped/LatticeParams.lean)
and [Encoding](QromOT/Grouped/Native.lean). The `BitCode.rank` example in
[Verify](Verify.lean) witnesses existence only. Prove polynomial sizes,
routing, answer encoding, invalid address behavior and clean coherent XOR
evaluation, including superpositions across session identifiers. Start from
[the binary oracle implementation](QromOT/Regev/Oracle) and
[its sampler assembly](QromOT/Regev/Sampling/Assembly.lean). Account for
the four branch labels, two ciphertext heads and masked pad oracle.
Check the grouped dimensions directly before reusing a binary bound.

### Implement the actual column tests

Trace `actualTests → keyTests → Switch.test` through
[KeyTest](QromOT/Grouped/KeyTest.lean), [FirstGame](QromOT/Grouped/FirstGame.lean)
and [BothHonest](QromOT/Grouped/BothHonest.lean). The test writes the
challenge matrices into the matrix slice and replaces one column.
It samples the surrounding table and tapes inside the test. Keep this
order and the same joint caller, including its initial advice.

The full table is a mathematical distribution. Materializing it takes
exponential space. Giving the table as advice would also violate the
resource bound. Adapt the binary proof's
[seeded oracle backend](QromOT/Efficiency/Oracle/Hash/NativeBank.lean) and
[execution comparison](QromOT/Efficiency/Execution/Close.lean).
Count every read, including those made during initialization and by
the simulated parties, and prove the seeded implementation preserves
the output distribution for each fixed challenge word. Preserve coherent
access and all rewrites. A comparison only on average over challenges
does not prove `Implemented`. If exact equality is unavailable, prove an
explicit approximation bound and propagate its two ensemble errors
through the column charges.

### Derive caller bounds and certify the simulator

Use [advised_absorption](QromOT/Efficiency/Execution/GlobalAbsorb.lean)
and [joint_budget](QromOT/Efficiency/Execution/Profile.lean) as starting
points. Prove the reachable reply bounds, including the external control
interface, and keep the initial entangled state independent of the
challenge. Certify the real machines and the grouped controller in every
corruption case. Reuse `Encoding.paired` for the execution equality.
Follow [strict_global_ot](QromOT/Efficiency/Execution/GlobalOT.lean) for
simulator eligibility, tester carry and final witness assembly.

There is a type mismatch to address early. `gaussian_execution` currently
fixes `AQ` and `AR` across security parameters. The general binary statement
allows `AQ k`, `AR k` and dependent wire families. Generalize
`actualTests` and the execution corollary if needed, or instantiate
`gaussian_reduction` pointwise and reuse `tests_small` and `residual_small`.
The CSLib witness can fix each corruption set after choosing the simulator.
Keep the same simulator in all cases.

## Acceptance checks

From `lean/`, fetch the dependency cache if needed and run

```sh
lake build Checks QromOT.Grouped QromOT.Theorem
lake env lean -DwarningAsError=true Verify.lean
```

The starting audit passed for 1,524 OT modules and 927 CSLib modules,
covering 72,346 declarations. Add the final theorem to the public imports
and to the signature and axiom checks. Inspect its printed type. The final
public statement should discharge `TestTime`, caller budgets, encoding
obligations and simulator eligibility internally. Preserve the existing
binary theorem and the per-context four-way reduction. The allowed axioms
are `propext`, `Classical.choice` and `Quot.sound`.
