/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import QromOT.Security.Reduction.Headline

/-!
# Concrete batch OT bounds by corruption set

The four results below use the simulator of `batchOT_realizes_batch169_le`. Here `Qm` and `Qb`
bound coherent queries to the main oracle and packet hash, respectively, over the entire linked
adversary/environment execution. Each bound holds for every execution satisfying its two
`IsCostBounded` hypotheses. In particular the caller need not multiply the maximum cost of one
adversary activation by the maximum number of activations.

| Corruption set | Theorem | Upper bound on distinguishing advantage |
| --- | --- | --- |
| Receiver | `receiver169_le` | `boundR169' Qm Qb` |
| Sender | `sender169_le` | `boundS169' Qm Qb` plus the key-game advantage of `R0` |
| Neither | `passive169_le` | `boundP169' Qm Qb` plus the key-game advantage of `R0P` |
| Both | `both169_eq_zero` | Zero for every query count |

At `Qm = Qb = 2^80` (up to that many queries **to each oracle**), numerical evaluation of the
closed forms gives approximately `2^-52.56` for the receiver, `2^-40.93` plus the key-game
term for the sender, and `2^-54.50` plus the key-game term for the passive case. Only the
sender bound includes the query-independent affine failure term `Profile.dAff`. The theorems
prove the symbolic inequalities. These decimal evaluations are rounded.
-/

namespace QromOT.BatchOTq.Final.Batch169

open QromOT.BatchOT QromOT.BatchOT.Instance QromOT.BatchOTq
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.CorruptSender.Batch169 (cfg169)
open QromOT.BatchOT.Receiver.Hiding169 (rowHiding169)
open OracleComp (IsCostBounded)

/-! ### The closed forms in two counts -/

/-- **The corrupt-receiver bound at `batch169`** in the main-table count `Qm` and the packet-hash
count `Qb`: the right-hand side of `receiverBound169_le`. -/
noncomputable def boundR169' (Qm Qb : ℕ) : ℝ :=
  4 * Qb / 2 ^ 136 +
    169 * 2 * √(Receiver.Freshness.paperL Qm) * (2 ^ (-228 : ℤ) + √((Qm : ℝ) / 2 ^ 576)) +
    4 * Qm / 2 ^ 136 + 2 * Qm / (2 ^ 135 * √2)

/-- **The corrupt-sender bound at `batch169`** in `Qm` and `Qb`: the right-hand side of
`senderBound169_le`. -/
noncomputable def boundS169' (Qm Qb : ℕ) : ℝ :=
  4 * Qm / 2 ^ 136 + 2 * Qm / 2 ^ 288 + 32 * √2 * ((Qb : ℝ) + 1) / 2 ^ 208 +
    (4 + 64 / 9 * ((Qb : ℝ) + 1) ^ 3) / 2 ^ 416 + (Profile.dAff : ℝ)

/-- **The passive bound at `batch169`** in `Qm` and `Qb` (`Qb` unused): the right-hand side of
`εP169_le`. -/
noncomputable def boundP169' (Qm _Qb : ℕ) : ℝ :=
  2 ^ (-69 : ℤ) + 338 * 2 ^ (-228 : ℤ) + 2 * Qm / (2 ^ 135 * √2)

theorem receiverBound169_le' (Qm Qb : ℕ) :
    Receiver.Case.receiverBound batch169 rowHiding169 Qm Qb ≤ boundR169' Qm Qb :=
  receiverBound169_le Qm Qb

theorem senderBound169_le' (Qm Qb : ℕ) :
    Sender.Case.senderBound batch169 (169 / 2 ^ 271) ps169 (1 / 2 ^ 41) Qm Qb ≤ boundS169' Qm Qb :=
  senderBound169_le Qm Qb

theorem εP169_le' (Qm Qb : ℕ) :
    Passive.εP batch169 sound169 rowHiding169 Qm Qb ≤ boundP169' Qm Qb :=
  εP169_le Qm Qb

/-- On the diagonal, the receiver's closed form is the headline's `boundR169`. -/
theorem boundR169'_diag (Q : ℕ) : boundR169' Q Q = boundR169 Q := rfl

/-- On the diagonal, the sender's closed form is the headline's `boundS169`. -/
theorem boundS169'_diag (Q : ℕ) : boundS169' Q Q = boundS169 Q := rfl

/-- On the diagonal, the passive closed form is the headline's `boundP169`. -/
theorem boundP169'_diag (Q : ℕ) : boundP169' Q Q = boundP169 Q := rfl

/-! ### The case statements as advantage bounds at the true counts (generic in `P`) -/

section Generic

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} {SReg : ℕ → Type}
  [∀ κ, Wires (SReg κ)] {ε : ℕ → ℕ → ℝ}
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {A : RealAdv P AdvQ AdvR LAdv}
  {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
  {κ : ℕ} {z : List Bool} {Qm Qb : ℕ}

/-- **`ReceiverCase` as an advantage bound at the true counts**: `ε Qm Qb`, for `Qm` and `Qb` the
cost bounds of the composite `ReceiverCase` names. -/
theorem receiverCase_qAdvantage_le_counts {simR : (κ : ℕ) → Simulator P (SReg κ)}
    (h : ReceiverCase P encS keyS simR ε)
    (hm : IsCostBounded (portCost (mainCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qb) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A simR) {1} Z κ z : ℝ) ≤ ε Qm Qb := by
  rw [qAdvantage, coe_advantage_eq_abs_toOuterMeasure]
  exact h AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z) {true} Qm Qb hm hb

variable [Nonempty P.RowPub]

/-- **`SenderCase` as an advantage bound at the true counts**: `ε Qm Qb` plus the reduction's gap
against the key game at the event `{true}`. -/
theorem senderCase_qAdvantage_le_counts {simS : (κ : ℕ) → Simulator P (SReg κ)}
    {RReg : ℕ → Type} [∀ κ, Wires (RReg κ)] {R0 : (κ : ℕ) → Sender.SenderRed P (RReg κ)}
    (h : Sender.SenderCase P encS keyS simS R0 ε)
    (hm : IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qb) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A simS) {0} Z κ z : ℝ) ≤
      ε Qm Qb +
        |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| := by
  rw [qAdvantage, coe_advantage_eq_abs_toOuterMeasure]
  exact h AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z) {true} Qm Qb hm hb

/-- **`PassiveCase` as an advantage bound at the true counts**: `ε Qm Qb` plus the reduction's gap
against the key game at the event `{true}`. -/
theorem passiveCase_qAdvantage_le_counts {simP : (κ : ℕ) → Simulator P (SReg κ)}
    {RReg : ℕ → Type} [∀ κ, Wires (RReg κ)] {R0P : (κ : ℕ) → Sender.SenderRed P (RReg κ)}
    (h : Passive.PassiveCase P encS keyS simP R0P ε)
    (hm : IsCostBounded (portCost (mainCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qb) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A simP) ∅ Z κ z : ℝ) ≤
      ε Qm Qb +
        |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| := by
  rw [qAdvantage, coe_advantage_eq_abs_toOuterMeasure]
  exact h AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z) {true} Qm Qb hm hb

/-! #### On the headline's simulator and reduction -/

variable (encS keyS) (scfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)

omit [Nonempty P.RowPub] in
/-- **The corrupt-receiver case on the headline's simulator, at the true counts**: with the
receiver corrupted, the advantage against `idealAdvC A (simAll …)` is at most `ε Qm Qb`. -/
theorem receiverCase_idealAdvC_le_counts
    (h : ReceiverCase P encS keyS (Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS)) ε)
    (hm : IsCostBounded (portCost (mainCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qb) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdvC A (simAll P encS keyS scfg H)) {1} Z κ z : ℝ) ≤ ε Qm Qb := by
  rw [qAdvantage_idealAdvC _ _ A A _ (Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS)) {1}
    (fun κ => simAll_one P encS keyS scfg H κ)]
  exact receiverCase_qAdvantage_le_counts h hm hb

/-- **The corrupt-sender case on the headline's simulator and reduction, at the true counts**:
with the sender corrupted, the advantage against `idealAdvC A (simAll …)` is at most `ε Qm Qb` plus
the advantage of `Z` linked with `redC keyS A (fun _ => redSel …)` against `KeyGame P keyS`. -/
theorem senderCase_idealAdvC_le_counts
    (h : Sender.SenderCase P encS keyS (fun _ => Sender.SimS.simS P keyS scfg)
      (fun _ => Sender.Key.R0 P keyS scfg) ε)
    (hm : IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qb) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdvC A (simAll P encS keyS scfg H)) {0} Z κ z : ℝ) ≤
      ε Qm Qb +
        ((Sender.KeyGame P keyS).adv
          (Z.linkWith (redC keyS A (fun _ => redSel P encS keyS scfg H)) {0}) κ z : ℝ) := by
  rw [qAdvantage_idealAdvC _ _ A A _ (fun _ => Sender.SimS.simS P keyS scfg) {0}
    (fun κ => simAll_zero P encS keyS scfg H κ),
    coe_keyGame_adv_redC keyS A _ (Sender.Key.R0 P keyS scfg) {0}
      (fun _ => redSel_of_ne P encS keyS scfg H (by decide))]
  exact senderCase_qAdvantage_le_counts (A := A) (Z := Z) (κ := κ) (z := z)
    (simS := fun _ => Sender.SimS.simS P keyS scfg) (R0 := fun _ => Sender.Key.R0 P keyS scfg) h hm hb

/-- **The passive case on the headline's simulator and reduction, at the true counts**: with no
party corrupted, the advantage against `idealAdvC A (simAll …)` is at most `ε Qm Qb` plus the
advantage of `Z` linked with `redC keyS A (fun _ => redSel …)` against `KeyGame P keyS`. -/
theorem passiveCase_idealAdvC_le_counts
    (h : Passive.PassiveCase P encS keyS (fun _ => Passive.SimP.simP P encS H)
      (fun _ => Passive.Key.R0P P encS keyS H) ε)
    (hm : IsCostBounded (portCost (mainCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qm)
    (hb : IsCostBounded (portCost (bindCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) Qb) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdvC A (simAll P encS keyS scfg H)) ∅ Z κ z : ℝ) ≤
      ε Qm Qb +
        ((Sender.KeyGame P keyS).adv
          (Z.linkWith (redC keyS A (fun _ => redSel P encS keyS scfg H)) ∅) κ z : ℝ) := by
  rw [qAdvantage_idealAdvC _ _ A A _ (fun _ => Passive.SimP.simP P encS H) ∅
    (fun κ => simAll_empty P encS keyS scfg H κ),
    coe_keyGame_adv_redC keyS A _ (Passive.Key.R0P P encS keyS H) ∅
      (fun _ => redSel_empty P encS keyS scfg H)]
  exact passiveCase_qAdvantage_le_counts (A := A) (Z := Z) (κ := κ) (z := z)
    (simP := fun _ => Passive.SimP.simP P encS H) (R0P := fun _ => Passive.Key.R0P P encS keyS H) h hm hb

end Generic

/-! ### The four corruption sets at `batch169`, at the true counts -/

section Cases

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv batch169 AdvQ AdvR LAdv)
  (Z : QEnvironment 2 (BatchInput batch169) (OTOutput batch169.Output) AdvQ AdvR
    (fun _ => LP batch169) LAdv)
  (κ : ℕ) (z : List Bool) {Qm Qb : ℕ}

/-- **The corrupt receiver at `batch169`, in the true counts, on its own simulator**: if the
environment's program, linked against the adversary lifted past the party port, makes at most `Qm`
coherent main-table queries and at most `Qb` coherent packet-hash queries, its advantage in telling
the real execution from the ideal one with `simR`, with the receiver corrupted, is at most
`boundR169' Qm Qb`. There is no key-game term. -/
theorem receiver169_qAdvantage_le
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
        A (idealAdv A (Receiver.Sim.simR batch169 (Receiver.Glue.rowsPart batch169 encS169)))
        {1} Z κ z : ℝ) ≤
      boundR169' Qm Qb :=
  (receiverCase_qAdvantage_le_counts
    (Receiver.Case.receiverCase encS169 keyS169 encS169_eval rowHiding169) hm hb).trans
    (receiverBound169_le' Qm Qb)

/-- **The corrupt receiver at `batch169`, on the headline's simulator**: with the receiver
corrupted, the advantage against `idealAdvC A (simAll …)` is at most `boundR169' Qm Qb`, under the
count hypotheses. Statistical: no key-game term. -/
theorem receiver169_le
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
        A (idealAdvC A (simAll batch169 encS169 keyS169 cfg169 rowHiding169)) {1} Z κ z : ℝ) ≤
      boundR169' Qm Qb := by
  have h := receiverCase_idealAdvC_le_counts encS169 keyS169 cfg169 rowHiding169
    (Receiver.Case.receiverCase encS169 keyS169 encS169_eval rowHiding169) hm hb
  exact h.trans (receiverBound169_le' Qm Qb)

/-- **The corrupt sender at `batch169`, on the headline's simulator and reduction**: with the
sender corrupted, the advantage against `idealAdvC A (simAll …)` is at most `boundS169' Qm Qb` plus
the advantage of `Z` linked with the headline's reduction `redC keyS169 A (fun _ => redSel …)`
(which is `R0` at `{0}`) against `KeyGame batch169 keyS169`, under the count hypotheses. -/
theorem sender169_le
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
        A (idealAdvC A (simAll batch169 encS169 keyS169 cfg169 rowHiding169)) {0} Z κ z : ℝ) ≤
      boundS169' Qm Qb +
        ((Sender.KeyGame batch169 keyS169).adv
          (Z.linkWith (redC keyS169 A (fun _ => redSel batch169 encS169 keyS169 cfg169
            rowHiding169)) {0}) κ z : ℝ) := by
  have h := senderCase_idealAdvC_le_counts encS169 keyS169 cfg169 rowHiding169
    (Sender.Case.senderCase encS169 keyS169 cfg169 hpad169 hrows169 hsolve169 zeroBound169
      sepBound169 rankBound169) hm hb
  exact h.trans (add_le_add (senderBound169_le' Qm Qb) le_rfl)

/-- **The passive case at `batch169`, on the headline's simulator and reduction**: with no party
corrupted, the advantage against `idealAdvC A (simAll …)` is at most `boundP169' Qm Qb` plus the
advantage of `Z` linked with the headline's reduction `redC keyS169 A (fun _ => redSel …)` (which is
`R0P` at `∅`) against `KeyGame batch169 keyS169`, under the count hypotheses. -/
theorem passive169_le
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
        A (idealAdvC A (simAll batch169 encS169 keyS169 cfg169 rowHiding169)) ∅ Z κ z : ℝ) ≤
      boundP169' Qm Qb +
        ((Sender.KeyGame batch169 keyS169).adv
          (Z.linkWith (redC keyS169 A (fun _ => redSel batch169 encS169 keyS169 cfg169
            rowHiding169)) ∅) κ z : ℝ) := by
  have h := passiveCase_idealAdvC_le_counts encS169 keyS169 cfg169 rowHiding169
    (Passive.Case.passiveCase encS169 keyS169 rowHiding169 sound169 keyS169_eval encS169_eval
      honestFormat169 bothTails169) hm hb
  exact h.trans (add_le_add (εP169_le' Qm Qb) le_rfl)

/-- **Both parties corrupted at `batch169`, on the headline's simulator**: the advantage against
`idealAdvC A (simAll …)` is `0`, for every adversary and environment, with no count. -/
theorem both169_eq_zero :
    qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (simAll batch169 encS169 keyS169 cfg169 rowHiding169)) Finset.univ Z κ z =
      0 := by
  rw [qAdvantage_idealAdvC _ _ A A _ (fun _ => Passive.SimP.simB batch169) Finset.univ
    (fun κ => simAll_univ batch169 encS169 keyS169 cfg169 rowHiding169 κ)]
  exact Passive.Case.bothCase_qAdvantage encS169 keyS169 A Z κ z

end Cases

end QromOT.BatchOTq.Final.Batch169
