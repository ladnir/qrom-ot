/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import EchoOT.BatchOTq.Final.Main
import EchoOT.BatchOTq.Final.Batch169.Bounds

/-!
# The headline: the batch OT at `batch169` realizes `fbatchOT` up to Module-LWE

`batchOT_realizes_batch169` is `batchOT_realizesUpTo` (`Final/Main.lean`) at the instance
`batch169`, with the samplers `encS169`, `keyS169`, the simulator data `cfg169`, row hiding
`rowHiding169` and soundness `sound169`, and every hypothesis discharged (`Final/Batch169/`). It
takes **no hypotheses**.

**The only computational assumption is Module-LWE.** It is not a hypothesis of the theorem: it
enters through the term `∑ j, (Gs j).adv (Z.linkWith (red A j) C) κ z` of `QRealizesUpTo`, with the
single game `Gs 0 = KeyGame batch169 keyS169` (real versus uniform keys) and the named reduction
`redC keyS169 A (fun _ => redSel …)`. Row hiding `rowHiding169` is proved, with
`τ ≤ 2⁻²²⁸` (`rowHiding169_τ_le`).

**Formerly assumed, now proved.** The old `Final.lean` was a conjunction of three cases under three
named hypotheses. All three are theorems here:

* `DecBound` (honest decryption failure `≤ 2⁻⁶⁹`): `DecBound.decBound_batch169`, inside
  `sound169`;
* the extraction hypothesis (the corrupt sender's packet-hash extraction): the compressed-oracle
  bounds E1/E2 (`extractErr₁`, `extractErr₂`), inside `Sender.Case.senderCase`;
* `PaperFreshness` (the corrupt receiver's freshness): `FreshnessProof.paperFreshnessQ`, inside
  `Receiver.Case.receiverCase`.

`batchOT_realizes_batch169_le` states the same with the error in closed form (`ε169`), by
`QEmulatesUpTo.mono` and the `_le` bounds of `Final/Batch169/Bounds.lean`.

`Final/Main.lean` and `Final/Batch169/Bounds.lean` are not modules, so neither is this file.

## Main definitions

* `boundR169`, `boundS169`, `boundP169`: the closed-form case bounds at the count `Q`.
* `ε169`: their sum, cut at `0`, at `Q = (countPoly pA pZ).eval κ`.

## Main results

* `batchOT_realizes_batch169`: with the error `εAll` of the three case bounds at `batch169`.
* `εAll_batch169_le`: that error is at most `ε169`.
* `batchOT_realizes_batch169_le`: with the error `ε169`.
-/

namespace EchoOT.BatchOTq.Final

open EchoOT.BatchOT EchoOT.BatchOT.Instance EchoOT.BatchOTq
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Final.Batch169
open scoped NNReal

/-- **The batch OT at `batch169` realizes `fbatchOT` up to the key game** (Module-LWE), with no
hypotheses.

The error is `εAll` of the three case bounds at `batch169`: at `Q = (pA κ + 1) + pZ κ · (pA κ + 2)`,
`(receiverBound Q Q)⁺ + (senderBound (169/2²⁷¹) ps169 2⁻⁴¹ Q Q)⁺ + (εP sound169 rowHiding169 Q Q)⁺`.
The simulator overhead is `simPoly (simConst batch169 1 1)` and the reduction overhead
`redPoly (redConst batch169 1 1)`: both samplers make one call. The single game is
`KeyGame batch169 keyS169`, the only computational assumption (Module-LWE). -/
theorem batchOT_realizes_batch169 :
    QRealizesUpTo (batchOT batch169 encS169 keyS169)
      ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty))
      (simPoly (simConst batch169 1 1))
      (εAll (Receiver.Case.receiverBound batch169 Receiver.Hiding169.rowHiding169)
        (Sender.Case.senderBound batch169 (169 / 2 ^ 271) ps169 (1 / 2 ^ 41))
        (Passive.εP batch169 sound169 Receiver.Hiding169.rowHiding169))
      (fun _ : Fin 1 => Sender.KeyGame batch169 keyS169)
      (fun A => idealAdvC A
        (simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (fun A _ => redC keyS169 A (fun _ =>
        redSel batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (redPoly (redConst batch169 1 1)) :=
  batchOT_realizesUpTo encS169 keyS169 CorruptSender.Batch169.cfg169
    Receiver.Hiding169.rowHiding169 sound169 keyS169_eval encS169_eval honestFormat169
    bothTails169 hrows169 hsolve169 zeroBound169 sepBound169 rankBound169
    keyS169_isQueryBounded encS169_isQueryBounded

/-! ### The error in closed form -/

/-- The corrupt-receiver bound at `batch169` in closed form, at the count `Q`
(`receiverBound169_le`). -/
noncomputable def boundR169 (Q : ℕ) : ℝ :=
  4 * Q / 2 ^ 136 + 169 * 2 * √(Receiver.Freshness.paperL Q) *
    (2 ^ (-228 : ℤ) + √((Q : ℝ) / 2 ^ 576)) + 4 * Q / 2 ^ 136 + 2 * Q / (2 ^ 135 * √2)

/-- The corrupt-sender bound at `batch169` in closed form, at the count `Q`
(`senderBound169_le`). -/
noncomputable def boundS169 (Q : ℕ) : ℝ :=
  4 * Q / 2 ^ 136 + 2 * Q / 2 ^ 288 + 32 * √2 * ((Q : ℝ) + 1) / 2 ^ 208 +
    (4 + 64 / 9 * ((Q : ℝ) + 1) ^ 3) / 2 ^ 416 + (Profile.dAff : ℝ)

/-- The passive bound at `batch169` in closed form, at the count `Q` (`εP169_le`). -/
noncomputable def boundP169 (Q : ℕ) : ℝ :=
  2 ^ (-69 : ℤ) + 338 * 2 ^ (-228 : ℤ) + 2 * Q / (2 ^ 135 * √2)

/-- **The error at `batch169` in closed form**: the three closed-form case bounds, cut at `0`, at
`Q = (countPoly pA pZ).eval κ = (pA κ + 1) + pZ κ · (pA κ + 2)`. -/
noncomputable def ε169 (pA pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  (boundR169 ((countPoly pA pZ).eval κ)).toNNReal +
    (boundS169 ((countPoly pA pZ).eval κ)).toNNReal +
    (boundP169 ((countPoly pA pZ).eval κ)).toNNReal

/-- **The error of `batchOT_realizes_batch169` is at most `ε169`**, pointwise. -/
theorem εAll_batch169_le (pA pZ : Polynomial ℕ) (κ : ℕ) :
    εAll (Receiver.Case.receiverBound batch169 Receiver.Hiding169.rowHiding169)
        (Sender.Case.senderBound batch169 (169 / 2 ^ 271) ps169 (1 / 2 ^ 41))
        (Passive.εP batch169 sound169 Receiver.Hiding169.rowHiding169) pA pZ κ ≤
      ε169 pA pZ κ :=
  add_le_add (add_le_add (Real.toNNReal_le_toNNReal (receiverBound169_le _ _))
    (Real.toNNReal_le_toNNReal (senderBound169_le _ _)))
    (Real.toNNReal_le_toNNReal (εP169_le _ _))

/-- **The headline with the error in closed form.** `batchOT batch169 encS169 keyS169` realizes
`fbatchOT batch169` up to the key game `KeyGame batch169 keyS169` (Module-LWE), with no hypotheses
and the error `ε169 pA pZ κ`, which at `Q = (pA κ + 1) + pZ κ · (pA κ + 2)` is

* corrupt receiver:
  `4Q/2¹³⁶ + 338 √(paperL Q) (2⁻²²⁸ + √(Q/2⁵⁷⁶)) + 4Q/2¹³⁶ + 2Q/(2¹³⁵ √2)`;
* corrupt sender:
  `4Q/2¹³⁶ + 2Q/2²⁸⁸ + 32 √2 (Q+1)/2²⁰⁸ + (4 + (64/9)(Q+1)³)/2⁴¹⁶ + d_aff`,
  with `d_aff = 169/2²⁷¹ + C(2¹⁶⁹,2) 7¹⁹⁸⁵/8¹⁹⁸⁵ + 2⁻⁴¹ < 2^-40.933` (`Profile.dAff_le`);
* passive: `2⁻⁶⁹ + 338 · 2⁻²²⁸ + 2Q/(2¹³⁵ √2)`;
* both corrupt: `0`. -/
theorem batchOT_realizes_batch169_le :
    QRealizesUpTo (batchOT batch169 encS169 keyS169)
      ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty))
      (simPoly (simConst batch169 1 1)) ε169
      (fun _ : Fin 1 => Sender.KeyGame batch169 keyS169)
      (fun A => idealAdvC A
        (simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (fun A _ => redC keyS169 A (fun _ =>
        redSel batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (redPoly (redConst batch169 1 1)) :=
  QEmulatesUpTo.mono batchOT_realizes_batch169 εAll_batch169_le

end EchoOT.BatchOTq.Final
