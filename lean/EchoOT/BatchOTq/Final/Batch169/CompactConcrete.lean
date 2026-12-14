/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import EchoOT.BatchOTq.Final.Compact169
import EchoOT.BatchOTq.Final.Batch169.Concrete

/-!
# Concrete batch OT bounds by corruption set, for the compact machines

`Concrete.lean` bounds each corruption set for the table-drawing simulator `Final.simAll` and the
reduction `Final.redC … Final.redSel`. This file proves the same bounds for the compact machines
of the headline `batchOT_realizes_batch169_compact_mlwe`: the simulator
`Compact.Dispatch.simAll` and the reduction `Compact.Dispatch.redC … Compact.Dispatch.redSel`.
Both are lazily sampled and answer oracle queries through cslib's `CompressedRO`.

The transfer is exact. At every corruption set the compact simulator has the same ideal-world
law as the table simulator (`Compact.Dispatch.world`), so the two `qAdvantage`s are equal
(`compact_qAdvantage_eq`). The compact reduction linked with any environment has the same law as
the table reduction in both worlds of the key game (`Compact.Dispatch.red_adv`), so the two
`KeyGame` advantages are equal (`compact_keyGame_adv_eq`). `compact_transfer` combines the two for
any bound of the form `e + KeyGame term`.

As in `Concrete.lean`, `Qm` and `Qb` bound coherent queries to the main oracle and to the packet
hash over the whole linked adversary/environment execution (the two `IsCostBounded` hypotheses).

| Corruption set | Theorem | Upper bound on distinguishing advantage |
| --- | --- | --- |
| Receiver | `receiver169_compact_le` | `boundR169' Qm Qb` |
| Sender | `sender169_compact_le` | `boundS169' Qm Qb` plus the key-game advantage of the compact reduction |
| Neither | `passive169_compact_le` | `boundP169' Qm Qb` plus the key-game advantage of the compact reduction |
| Both | `both169_compact_eq_zero` | Zero for every query count |

**At `Qm = Qb = 2^80`** (up to that many queries to each oracle), numerical evaluation of the
closed forms gives approximately `2^-52.56` for the receiver, `2^-40.93` plus the key-game term
for the sender, and `2^-54.50` plus the key-game term for the passive case. These bounds hold for
the compact machines of the headline, not only for the table machines. The theorems prove the
symbolic inequalities; the decimal evaluations are rounded and not machine-checked.

**Against single-challenge module-LWE.** The key-game term of the sender and passive cases is
replaced by the `MLWEGame` advantage of the switched compact reduction `switchRed (redC …)`, in
the two forms of `Final/MLWE.lean`:

* additive (`sender169_compact_mlwe_le`, `passive169_compact_mlwe_le`):
  `… + MLWEGame.adv (…) + (1 - pivotSucc)`, with `1 - pivotSucc ≤ 2⁻⁴⁰⁸⁵`
  (`one_sub_pivotSucc_le`);
* multiplicative (`sender169_compact_mlwe_le_div`, `passive169_compact_mlwe_le_div`):
  `… + MLWEGame.adv (…) / pivotSucc`.

Unlike the headline, whose error `ε169` sums the three nonzero case bounds at the lifted query
count, each theorem here charges only its own case at the true counts.

`Final/Compact169.lean` is not a module, so neither is this file.
-/

namespace EchoOT.BatchOTq.Final.Batch169

open EchoOT.BatchOT EchoOT.BatchOT.Instance EchoOT.BatchOTq
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT.CorruptSender.Batch169 (cfg169)
open EchoOT.BatchOT.Receiver.Hiding169 (rowHiding169)
open OracleComp (IsCostBounded)
open scoped NNReal

/-! ### The generic transfer from the table machines to the compact machines -/

section Generic

variable {P : Params} [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
  (scfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv)
  (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv)
  (κ : ℕ) (z : List Bool) (C : Finset (Fin 2))

omit [Nonempty P.RowPub] in
/-- **The compact simulator has the table simulator's advantage** at every corruption set, against
every adversary and environment: the ideal worlds are equal in law (`Compact.Dispatch.world`). -/
theorem compact_qAdvantage_eq :
    qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll P encS keyS scfg H)) C Z κ z =
      qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Final.simAll P encS keyS scfg H)) C Z κ z :=
  Compact.idealAdv_advantage_eq
    (S := fun k => Compact.Dispatch.simAll P encS keyS scfg H k C)
    (S' := fun k => Final.simAll P encS keyS scfg H k C) A κ C (batchOT P encS keyS)
    (Compact.Dispatch.world encS keyS scfg H κ C (Compact.ReceiverCore.simRc_run encS κ {1})) Z z

/-- **The compact reduction has the table reduction's key-game advantage** at every corruption
set, linked with every environment: the linked runs are equal in both worlds of the key game
(`Compact.Dispatch.red_adv`, with `Compact.ActiveReduction.compact_audited`). -/
theorem compact_keyGame_adv_eq :
    (Sender.KeyGame P keyS).adv
        (Z.linkWith (Compact.Dispatch.redC keyS A (fun _ =>
          Compact.Dispatch.redSel P encS keyS H)) C) κ z =
      (Sender.KeyGame P keyS).adv
        (Z.linkWith (Final.redC keyS A (fun _ => Final.redSel P encS keyS scfg H)) C) κ z :=
  Compact.Dispatch.red_adv encS keyS scfg H A κ C
    (fun law => Compact.ActiveReduction.compact_audited scfg law κ keyS) Z z

/-- **Transfer of a per-corruption-set bound** from the table machines to the compact machines: a
bound `e + KeyGame term` on the advantage against `Final.simAll`, with the key-game term of
`Final.redC … Final.redSel`, holds unchanged against `Compact.Dispatch.simAll`, with the key-game
term of `Compact.Dispatch.redC … Compact.Dispatch.redSel`. -/
theorem compact_transfer (e : ℝ)
    (hold : (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Final.simAll P encS keyS scfg H)) C Z κ z : ℝ) ≤
      e + ((Sender.KeyGame P keyS).adv
        (Z.linkWith (Final.redC keyS A (fun _ => Final.redSel P encS keyS scfg H)) C) κ z : ℝ)) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll P encS keyS scfg H)) C Z κ z : ℝ) ≤
      e + ((Sender.KeyGame P keyS).adv
        (Z.linkWith (Compact.Dispatch.redC keyS A (fun _ =>
          Compact.Dispatch.redSel P encS keyS H)) C) κ z : ℝ) := by
  rw [compact_qAdvantage_eq encS keyS scfg H A Z κ z C,
    compact_keyGame_adv_eq encS keyS scfg H A Z κ z C]
  exact hold

end Generic

/-! ### The four corruption sets at `batch169`, on the headline's compact machines -/

section Cases

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv batch169 AdvQ AdvR LAdv)
  (Z : QEnvironment 2 (BatchInput batch169) (OTOutput batch169.Output) AdvQ AdvR
    (fun _ => LP batch169) LAdv)
  (κ : ℕ) (z : List Bool) {Qm Qb : ℕ}

/-- **The corrupt receiver at `batch169`, on the headline's compact simulator**: with the receiver
corrupted, the advantage against `idealAdvC A (Compact.Dispatch.simAll …)` is at most
`boundR169' Qm Qb`, under the count hypotheses. Statistical: no key-game term. -/
theorem receiver169_compact_le
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ {1}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ {1}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        {1} Z κ z : ℝ) ≤
      boundR169' Qm Qb :=
  (congrArg NNReal.toReal
    (compact_qAdvantage_eq encS169 keyS169 cfg169 rowHiding169 A Z κ z {1})).le.trans
    (receiver169_le A Z κ z hm hb)

/-- **The corrupt sender at `batch169`, on the headline's compact simulator and reduction**: with
the sender corrupted, the advantage against `idealAdvC A (Compact.Dispatch.simAll …)` is at most
`boundS169' Qm Qb` plus the advantage of `Z` linked with the headline's compact reduction
`Compact.Dispatch.redC keyS169 A (fun _ => Compact.Dispatch.redSel …)` against
`KeyGame batch169 keyS169`, under the count hypotheses. -/
theorem sender169_compact_le
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ {0}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ {0}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        {0} Z κ z : ℝ) ≤
      boundS169' Qm Qb +
        ((Sender.KeyGame batch169 keyS169).adv
          (Z.linkWith (Compact.Dispatch.redC keyS169 A (fun _ =>
            Compact.Dispatch.redSel batch169 encS169 keyS169 rowHiding169)) {0}) κ z : ℝ) :=
  compact_transfer encS169 keyS169 cfg169 rowHiding169 A Z κ z {0} _
    (sender169_le A Z κ z hm hb)

/-- **The passive case at `batch169`, on the headline's compact simulator and reduction**: with no
party corrupted, the advantage against `idealAdvC A (Compact.Dispatch.simAll …)` is at most
`boundP169' Qm Qb` plus the advantage of `Z` linked with the headline's compact reduction
`Compact.Dispatch.redC keyS169 A (fun _ => Compact.Dispatch.redSel …)` against
`KeyGame batch169 keyS169`, under the count hypotheses. -/
theorem passive169_compact_le
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ ∅).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ ∅).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        ∅ Z κ z : ℝ) ≤
      boundP169' Qm Qb +
        ((Sender.KeyGame batch169 keyS169).adv
          (Z.linkWith (Compact.Dispatch.redC keyS169 A (fun _ =>
            Compact.Dispatch.redSel batch169 encS169 keyS169 rowHiding169)) ∅) κ z : ℝ) :=
  compact_transfer encS169 keyS169 cfg169 rowHiding169 A Z κ z ∅ _
    (passive169_le A Z κ z hm hb)

/-- **Both parties corrupted at `batch169`, on the headline's compact simulator**: the advantage
against `idealAdvC A (Compact.Dispatch.simAll …)` is `0`, for every adversary and environment,
with no count. -/
theorem both169_compact_eq_zero :
    qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        Finset.univ Z κ z =
      0 :=
  (compact_qAdvantage_eq encS169 keyS169 cfg169 rowHiding169 A Z κ z Finset.univ).trans
    (both169_eq_zero A Z κ z)

/-! ### The sender and passive cases against single-challenge module-LWE -/

/-- **The corrupt sender at `batch169` against `MLWEGame`, additive form**: the bound of
`sender169_compact_le` with the key-game term replaced by the `MLWEGame` advantage of the switched
compact reduction plus the pivot failure probability `1 - pivotSucc ≤ 2⁻⁴⁰⁸⁵`. -/
theorem sender169_compact_mlwe_le
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ {0}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ {0}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        {0} Z κ z : ℝ) ≤
      boundS169' Qm Qb +
        (MLWEGame.adv (Z.linkWith (switchRed (Compact.Dispatch.redC keyS169 A (fun _ =>
          Compact.Dispatch.redSel batch169 encS169 keyS169 rowHiding169))) {0}) κ z : ℝ) +
        ((1 - pivotSucc : ℝ≥0) : ℝ) := by
  refine (sender169_compact_le A Z κ z hm hb).trans ?_
  rw [add_assoc, adv_linkWith_switchRed, ← NNReal.coe_add]
  exact add_le_add le_rfl (NNReal.coe_le_coe.mpr (keyGame_adv_le keyS169 keyS169_eval _ κ z))

/-- **The corrupt sender at `batch169` against `MLWEGame`, multiplicative form**: the bound of
`sender169_compact_le` with the key-game term replaced by the `MLWEGame` advantage of the switched
compact reduction divided by `pivotSucc`. -/
theorem sender169_compact_mlwe_le_div
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ {0}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ {0}).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        {0} Z κ z : ℝ) ≤
      boundS169' Qm Qb +
        (MLWEGame.adv (Z.linkWith (switchRed (Compact.Dispatch.redC keyS169 A (fun _ =>
          Compact.Dispatch.redSel batch169 encS169 keyS169 rowHiding169))) {0}) κ z : ℝ) /
          (pivotSucc : ℝ) := by
  refine (sender169_compact_le A Z κ z hm hb).trans (le_of_eq ?_)
  rw [adv_linkWith_switchRed, keyGame_adv_eq_div keyS169 keyS169_eval, NNReal.coe_div]

/-- **The passive case at `batch169` against `MLWEGame`, additive form**: the bound of
`passive169_compact_le` with the key-game term replaced by the `MLWEGame` advantage of the switched
compact reduction plus the pivot failure probability `1 - pivotSucc ≤ 2⁻⁴⁰⁸⁵`. -/
theorem passive169_compact_mlwe_le
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ ∅).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ ∅).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        ∅ Z κ z : ℝ) ≤
      boundP169' Qm Qb +
        (MLWEGame.adv (Z.linkWith (switchRed (Compact.Dispatch.redC keyS169 A (fun _ =>
          Compact.Dispatch.redSel batch169 encS169 keyS169 rowHiding169))) ∅) κ z : ℝ) +
        ((1 - pivotSucc : ℝ≥0) : ℝ) := by
  refine (passive169_compact_le A Z κ z hm hb).trans ?_
  rw [add_assoc, adv_linkWith_switchRed, ← NNReal.coe_add]
  exact add_le_add le_rfl (NNReal.coe_le_coe.mpr (keyGame_adv_le keyS169 keyS169_eval _ κ z))

/-- **The passive case at `batch169` against `MLWEGame`, multiplicative form**: the bound of
`passive169_compact_le` with the key-game term replaced by the `MLWEGame` advantage of the switched
compact reduction divided by `pivotSucc`. -/
theorem passive169_compact_mlwe_le_div
    (hm : IsCostBounded (portCost (mainCost batch169))
      ((((A κ ∅).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost batch169))
      ((((A κ ∅).liftRight (LP batch169)
        (partySpec 2 (BatchInput batch169) (OTOutput batch169.Output))).host (Z.Reg κ)).link
          (Z κ z)) Qb) :
    (qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (Compact.Dispatch.simAll batch169 encS169 keyS169 cfg169 rowHiding169))
        ∅ Z κ z : ℝ) ≤
      boundP169' Qm Qb +
        (MLWEGame.adv (Z.linkWith (switchRed (Compact.Dispatch.redC keyS169 A (fun _ =>
          Compact.Dispatch.redSel batch169 encS169 keyS169 rowHiding169))) ∅) κ z : ℝ) /
          (pivotSucc : ℝ) := by
  refine (passive169_compact_le A Z κ z hm hb).trans (le_of_eq ?_)
  rw [adv_linkWith_switchRed, keyGame_adv_eq_div keyS169 keyS169_eval, NNReal.coe_div]

end Cases

end EchoOT.BatchOTq.Final.Batch169
