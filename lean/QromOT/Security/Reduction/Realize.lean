/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module

public import QromOT.Security.Reduction.Budget
public import QromOT.Security.Passive.Statement
public import QromOT.Security.Passive.Case.Chain
public import QromOT.Security.Receiver.Glue
public import QromOT.Security.Receiver.Sim
public import QromOT.Security.Sender.SimS.Sim
public import QromOT.Security.Sender.Key.Red
public import QromOT.Security.Passive.SimP.Sim
public import QromOT.Security.Passive.SimP.Both
public import QromOT.Security.Passive.Key.Red
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Reduction

/-!
# The batch OT realizes `fbatchOT` up to the key game, from the four corruption cases

`batchOT_realizesUpTo_of_cases`: from the four case statements (`ReceiverCase`, `SenderCase`,
`PassiveCase`, `BothCase`) with their concrete simulators and reductions, and the query bounds of
the samplers `keyS` and `encS`,

`QRealizesUpTo (batchOT P encS keyS) (fbatchOT P).toQ g ε (fun _ : Fin 1 => KeyGame P keyS) sim red r`.

## The design

* **The simulator** `sim A := idealAdvC A (simAll …)`. `idealAdvC` is `idealAdv` with a simulator
  per set of corrupted parties: register `A.Reg κ ⊕ SReg κ`, machine `(A κ C).comp (simC κ C)`.
  `simAll κ C` is `simS` at `{0}`, `simR` (for `rowsPart P encS`) at `{1}`, `simP` at `∅`, and
  `simB` otherwise (that is, at `univ`). At each `C` the execution with `idealAdvC A simAll` is the
  one with `idealAdv A (fun κ => simAll κ C)` (`qAdvantage_idealAdvC`, by `rfl`).
* **The reduction** `red A 0 := redC keyS A (fun _ => redSel …)`: register `A.Reg κ ⊕ Empty`,
  machine `((A κ C).liftRight …).comp (redSel C)`, where `redSel C` is `R0P` at `∅` and `R0`
  otherwise. Linked below an environment, its advantage against `KeyGame P keyS` is the case
  statements' reduction gap (`coe_keyGame_adv_redC`, by `QGame.adv_linkWith` and
  `QMachine.run_comp_assoc`). At `{1}` and `univ` the term is spurious; it is nonnegative.
* **The error** `εAll εR εS εP pA pZ κ` is the sum of the `toNNReal`s of the three case bounds at
  `Q = (countPoly pA pZ).eval κ`, the counts of `Final/Budget.lean`.
* **The budgets.** Every simulator makes at most `simConst P ck ce` calls per activation and in its
  initial sampler, and every reduction at most `redConst P ck ce`; both are constants. So
  `pS = pA * (c + 1) + c` (`IsBounded.comp`), `g = X * (c + 1) + c`, and
  `r = (X + 1) * (c' + 1) + c'` (`isBounded_liftRight`, `IsBounded.comp`).

## Main definitions

* `idealAdvC`, `simAll`, `redSel`, `redC`, `εAll`, `simConst`, `redConst`, `simBudget`, `simPoly`,
  `redPoly`.

## Main results

* `qAdvantage_idealAdvC`, `coe_keyGame_adv_redC`: the bridges to the case statements.
* `simAll_isBounded`, `redSel_isBounded`: the budgets.
* `batchOT_realizesUpTo_of_cases`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Final

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender Cslib
  Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open OracleComp (IsQueryBounded IsCostBounded)
open scoped NNReal BigOperators

/-! ### Finite lending -/

/-- The network port of `batchOT` lends finitely many wires. -/
instance finite_LN (P : Params) (q : NetQ P) : Finite (LN P q) := by
  rcases q with _ | _ | _ | (_ | _) <;>
    first
    | exact (inferInstance : Finite Empty)
    | exact (inferInstance : Finite (Fin _))

/-! ### The simulator per set of corrupted parties -/

variable {P : Params}

/-- **The ideal adversary with a simulator per set of corrupted parties**: the real adversary in
front of `simC κ C`, as `idealAdv` with its simulator chosen by `C`. -/
def idealAdvC {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {SReg : ℕ → Type}
    [∀ κ, Wires (SReg κ)] (A : RealAdv P AdvQ AdvR LAdv)
    (simC : (κ : ℕ) → Finset (Fin 2) → Simulator P (SReg κ)) : IdealAdv P AdvQ AdvR LAdv where
  Reg κ := A.Reg κ ⊕ SReg κ
  machine κ C := (A κ C).comp (simC κ C)

/-- **The bridge to `idealAdv`**: at the corrupted parties `C`, the execution with
`idealAdvC A simC` is the execution with `idealAdv A S`, whenever `simC κ C = S κ`. -/
theorem qAdvantage_idealAdvC {Out' O : ℕ → Type} [∀ κ, Wires (Out' κ)] [∀ κ, Wires (O κ)]
    {NetQ' NetR' : Type} {LN' : ℕ → NetQ' → Type}
    (π : QProtocol 2 (BatchInput P) (OTOutput P.Output) NetQ' NetR' Out' (fun _ => LP P) LN')
    (φ : QProtocol 2 (BatchInput P) (OTOutput P.Output) OTBackdoor OTBackdoorReply O
      (fun _ => LP P) (fun _ _ => Empty))
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {SReg : ℕ → Type} [∀ κ, Wires (SReg κ)]
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) NetQ' NetR' AdvQ AdvR
      (fun _ => LP P) LN' LAdv)
    (A' : RealAdv P AdvQ AdvR LAdv)
    (simC : (κ : ℕ) → Finset (Fin 2) → Simulator P (SReg κ))
    (S : (κ : ℕ) → Simulator P (SReg κ)) (C : Finset (Fin 2)) (h : ∀ κ, simC κ C = S κ)
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv)
    (κ : ℕ) (z : List Bool) :
    qAdvantage π φ A (idealAdvC A' simC) C Z κ z = qAdvantage π φ A (idealAdv A' S) C Z κ z := by
  obtain rfl : (fun κ => simC κ C) = S := funext h
  rfl

/-! ### The reduction per set of corrupted parties -/

section Red

variable [Nonempty P.RowPub]

/-- **The reduction with a key-game reduction per set of corrupted parties**: the real adversary,
lifted past the party port, in front of `sel κ C`. -/
noncomputable def redC (keyS : ProbComp P.KeyCoins) {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : RealAdv P AdvQ AdvR LAdv) (sel : ℕ → Finset (Fin 2) → Sender.SenderRed P Empty) :
    QExecReduction 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv
      (Sender.KeyGame P keyS) where
  Reg κ := A.Reg κ ⊕ Empty
  machine κ C :=
    ((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp (sel κ C)

/-- **The bridge to the case statements' reduction term**: the advantage of `Z` linked with
`redC keyS A sel` against the key game, at `C`, is the gap of the lifted adversary in front of
`R = sel κ C` composed with the two worlds of the key game, at the event `{true}`. -/
theorem coe_keyGame_adv_redC (keyS : ProbComp P.KeyCoins) {AdvQ AdvR : Type}
    {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv)
    (sel : ℕ → Finset (Fin 2) → Sender.SenderRed P Empty) (R : Sender.SenderRed P Empty)
    (C : Finset (Fin 2)) (h : ∀ κ, sel κ C = R)
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv)
    (κ : ℕ) (z : List Bool) :
    ((Sender.KeyGame P keyS).adv (Z.linkWith (redC keyS A sel) C) κ z : ℝ) =
      |(((((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
            (R.comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
              (Z.init κ z)).toOuterMeasure {true}).toReal -
        (((((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
            (R.comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
              (Z.init κ z)).toOuterMeasure {true}).toReal| := by
  have e : ∀ W : QWorld (fun _ _ => Empty) (Sender.KeySpec P),
      (((redC keyS A sel) κ C).comp (W κ)).run (Z κ z) (Z.init κ z) =
        ((((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (R.comp (W κ))).run (Z κ z) (Z.init κ z)) := fun W => by
    rw [← h κ]
    exact QMachine.run_comp_assoc _ _ _ _ _
  rw [QGame.adv_linkWith, coe_advantage_eq_abs_toOuterMeasure]
  exact congrArg₂ (fun p q : PMF Bool =>
    |(p.toOuterMeasure {true}).toReal - (q.toOuterMeasure {true}).toReal|) (e _) (e _)

end Red

/-- The `else` branch of an `if` whose condition fails. -/
theorem ite_of_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by
  simp [h]

/-- The `then` branch of an `if` whose condition holds. -/
theorem ite_of_pos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  simp [h]

/-! ### The dispatch -/

section Dispatch

variable (P) [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)
  (H : RowHiding P)

/-- **The simulators**, by the corrupted parties: `simS` at `{0}`, `simR` at `{1}`, `simP` at `∅`,
`simB` otherwise (at `univ`). -/
noncomputable def simAll (κ : ℕ) (C : Finset (Fin 2)) : Simulator P Empty :=
  if C = {0} then Sender.SimS.simS P keyS scfg
  else if C = {1} then Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS) κ
  else if C = ∅ then Passive.SimP.simP P encS H
  else Passive.SimP.simB P

/-- **The key-game reductions**, by the corrupted parties: `R0P` at `∅`, `R0` otherwise. -/
noncomputable def redSel (C : Finset (Fin 2)) : Sender.SenderRed P Empty :=
  if C = ∅ then Passive.Key.R0P P encS keyS H else Sender.Key.R0 P keyS scfg

theorem simAll_zero (κ : ℕ) : simAll P encS keyS scfg H κ {0} = Sender.SimS.simS P keyS scfg := by
  unfold simAll
  rw [ite_of_pos rfl]

theorem simAll_one (κ : ℕ) :
    simAll P encS keyS scfg H κ {1} = Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS) κ := by
  unfold simAll
  rw [ite_of_neg (by decide), ite_of_pos rfl]

theorem simAll_empty (κ : ℕ) : simAll P encS keyS scfg H κ ∅ = Passive.SimP.simP P encS H := by
  unfold simAll
  rw [ite_of_neg (by decide), ite_of_neg (by decide), ite_of_pos rfl]

theorem simAll_univ (κ : ℕ) : simAll P encS keyS scfg H κ Finset.univ = Passive.SimP.simB P := by
  unfold simAll
  rw [ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide)]

theorem redSel_empty : redSel P encS keyS scfg H ∅ = Passive.Key.R0P P encS keyS H := by
  unfold redSel
  rw [ite_of_pos rfl]

theorem redSel_of_ne {C : Finset (Fin 2)} (hC : C ≠ ∅) :
    redSel P encS keyS scfg H C = Sender.Key.R0 P keyS scfg := by
  unfold redSel
  rw [ite_of_neg hC]

/-! ### The budgets -/

/-- The budget of every simulator: the sum of the four simulators' budgets. -/
def simConst (ck ce : ℕ) : ℕ :=
  (Fintype.card P.Row * ce + 2 + 8) + (Fintype.card (P.Row × ZMod 2) * ck + 5) +
    (Fintype.card P.Row * ce + 13) + 2

/-- The budget of every key-game reduction: the sum of the budgets of `R0` and `R0P`. -/
def redConst (ck ce : ℕ) : ℕ :=
  (Fintype.card (P.Row × ZMod 2) * ck + 7) + (Fintype.card P.Row * (ck + ce) + 17)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- **The rows coin's budget**: two uniform offsets and the encryption coins of every row. -/
theorem rowsPart_coinS_isQueryBounded {ce : ℕ} (he : IsQueryBounded encS ce) :
    IsQueryBounded (Receiver.Glue.rowsPart P encS).coinS (Fintype.card P.Row * ce + 2) := by
  have u := uniform_isQueryBounded
  have hs := samplePi_isQueryBounded (ι := P.Row) he
  exact ((u _).bind fun _ => (u _).bind fun _ => hs.bind fun _ => IsCostBounded.pure _ 0).mono
    (by omega)

/-- **Every simulator's budget**: `simConst P ck ce`, whatever `κ` and `C`. -/
theorem simAll_isBounded {ck ce : ℕ} (hk : IsQueryBounded keyS ck)
    (he : IsQueryBounded encS ce) (κ : ℕ) (C : Finset (Fin 2)) :
    (simAll P encS keyS scfg H κ C).IsBounded (simConst P ck ce) := by
  unfold simAll
  split_ifs
  · exact (Sender.SimS.simS_isBounded P keyS scfg hk).mono (by unfold simConst; omega)
  · exact (Receiver.Sim.simR_isBounded P _ (rowsPart_coinS_isQueryBounded P encS he) κ).mono
      (by unfold simConst; omega)
  · exact (Passive.SimP.simP_isBounded P encS H he).mono (by unfold simConst; omega)
  · exact (Passive.SimP.simB_isBounded P).mono (by unfold simConst; omega)

/-- **Every key-game reduction's budget**: `redConst P ck ce`, whatever `C`. -/
theorem redSel_isBounded {ck ce : ℕ} (hk : IsQueryBounded keyS ck)
    (he : IsQueryBounded encS ce) (C : Finset (Fin 2)) :
    (redSel P encS keyS scfg H C).IsBounded (redConst P ck ce) := by
  unfold redSel
  split_ifs
  · exact (Passive.Key.R0P_isBounded P encS keyS H hk he).mono (by unfold redConst; omega)
  · exact (Sender.Key.R0_isBounded P keyS scfg hk).mono (by unfold redConst; omega)

end Dispatch

/-- The simulator's budget for an adversary with budget `pA`: `pA * (c + 1) + c`. -/
noncomputable def simBudget (pA : Polynomial ℕ) (c : ℕ) : Polynomial ℕ :=
  pA * Polynomial.C (c + 1) + Polynomial.C c

/-- The simulator overhead: `g = X * (c + 1) + c`. -/
noncomputable def simPoly (c : ℕ) : Polynomial ℕ :=
  Polynomial.X * Polynomial.C (c + 1) + Polynomial.C c

/-- The reduction overhead: `r = (X + 1) * (c + 1) + c`. -/
noncomputable def redPoly (c : ℕ) : Polynomial ℕ :=
  (Polynomial.X + 1) * Polynomial.C (c + 1) + Polynomial.C c

/-- **The error**: the sum of the three case bounds, cut at `0`, at the counts
`Q = (countPoly pA pZ).eval κ`. -/
noncomputable def εAll (εR εS εP : ℕ → ℕ → ℝ) (pA pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  (εR ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ)).toNNReal +
    (εS ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ)).toNNReal +
    (εP ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ)).toNNReal

/-- A real bound `e + b` gives the bound `E + b` for every `E ≥ e.toNNReal`. -/
theorem nnreal_le_of_real {a b E : ℝ≥0} {e : ℝ} (h : (a : ℝ) ≤ e + b) (hE : e.toNNReal ≤ E) :
    a ≤ E + b := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  have hE' : e ≤ (E : ℝ) := (Real.le_coe_toNNReal e).trans (NNReal.coe_le_coe.mpr hE)
  linarith

/-- The four sets of corrupted parties of two parties. -/
theorem fin2_cases (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by
  revert C
  decide

/-! ### The top-level theorem -/

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The batch OT realizes `fbatchOT` up to the 169-key game, from the four cases.** Given the
corrupt-receiver, corrupt-sender, passive and both-corrupt cases with their concrete simulators
(`simR` for `rowsPart P encS`, `simS`, `simP`, `simB`) and key-game reductions (`R0`, `R0P`), and
the query bounds `ck` of `keyS` and `ce` of `encS`, `batchOT P encS keyS` realizes `fbatchOT P` with
the simulator `idealAdvC A (simAll …)`, the reduction `redC keyS A (fun _ => redSel …)` to the key
game, the error `εAll εR εS εP`, and the overheads `simPoly (simConst P ck ce)` and
`redPoly (redConst P ck ce)`. -/
theorem batchOT_realizesUpTo_of_cases (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (scfg : SimConfig P) (H : RowHiding P) {εR εS εP : ℕ → ℕ → ℝ} {ck ce : ℕ}
    (hR : ReceiverCase P encS keyS (Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS)) εR)
    (hS : Sender.SenderCase P encS keyS (fun _ => Sender.SimS.simS P keyS scfg)
      (fun _ => Sender.Key.R0 P keyS scfg) εS)
    (hP : Passive.PassiveCase P encS keyS (fun _ => Passive.SimP.simP P encS H)
      (fun _ => Passive.Key.R0P P encS keyS H) εP)
    (hB : Passive.BothCase P encS keyS (fun _ => Passive.SimP.simB P))
    (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce) :
    QRealizesUpTo (batchOT P encS keyS)
      ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty))
      (simPoly (simConst P ck ce)) (εAll εR εS εP) (fun _ : Fin 1 => Sender.KeyGame P keyS)
      (fun A => idealAdvC A (simAll P encS keyS scfg H))
      (fun A _ => redC keyS A (fun _ => redSel P encS keyS scfg H))
      (redPoly (redConst P ck ce)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  refine ⟨simBudget pA (simConst P ck ce), fun κ C => ?_, fun κ => ?_, fun _ κ C => ?_,
    fun C Z pZ hZ κ z => ?_⟩
  · -- the simulator's budget
    refine ((hA κ C).comp (simAll_isBounded P encS keyS scfg H hk he κ C)).mono (le_of_eq ?_)
    simp only [simBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  · -- the simulator overhead
    simp only [simBudget, simPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _
  · -- the reduction's budget
    refine ((QMachine.isBounded_liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
      (hA κ C)).comp (redSel_isBounded P encS keyS scfg H hk he C)).mono ?_
    simp only [redPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  · -- the advantage, by the corrupted parties
    rw [Fin.sum_univ_one]
    rcases fin2_cases C with rfl | rfl | rfl | rfl
    · -- no party corrupted: the passive case
      rw [qAdvantage_idealAdvC _ _ A A _ (fun _ => Passive.SimP.simP P encS H) ∅
        (fun κ => simAll_empty P encS keyS scfg H κ)]
      refine nnreal_le_of_real ?_ (show _ ≤ εAll εR εS εP pA pZ κ from le_add_left le_rfl)
      rw [coe_keyGame_adv_redC keyS A _ (Passive.Key.R0P P encS keyS H) ∅
        (fun _ => redSel_empty P encS keyS scfg H)]
      exact Passive.Case.passiveCase_qAdvantage_le hP hA hZ κ z
    · -- the sender corrupted
      rw [qAdvantage_idealAdvC _ _ A A _ (fun _ => Sender.SimS.simS P keyS scfg) {0}
        (fun κ => simAll_zero P encS keyS scfg H κ)]
      refine nnreal_le_of_real ?_
        (show _ ≤ εAll εR εS εP pA pZ κ from le_add_right (le_add_left le_rfl))
      rw [coe_keyGame_adv_redC keyS A _ (Sender.Key.R0 P keyS scfg) {0}
        (fun _ => redSel_of_ne P encS keyS scfg H (by decide))]
      exact senderCase_qAdvantage_le hS hA hZ κ z
    · -- the receiver corrupted
      rw [qAdvantage_idealAdvC _ _ A A _ (Receiver.Sim.simR P (Receiver.Glue.rowsPart P encS))
        {1} (fun κ => simAll_one P encS keyS scfg H κ)]
      refine nnreal_le_of_real ?_
        (show _ ≤ εAll εR εS εP pA pZ κ from le_add_right (le_add_right le_rfl))
      exact (receiverCase_qAdvantage_le hR hA hZ κ z).trans (le_add_of_nonneg_right (by positivity))
    · -- both parties corrupted: the executions are equal
      rw [qAdvantage_idealAdvC _ _ A A _ (fun _ => Passive.SimP.simB P) Finset.univ
        (fun κ => simAll_univ P encS keyS scfg H κ)]
      have h0 : qAdvantage (batchOT P encS keyS)
          ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
          (idealAdv A (fun _ => Passive.SimP.simB P)) Finset.univ Z κ z = 0 := by
        rw [qAdvantage, qExec, qExec,
          hB AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z)]
        exact Game.advantage_self _
      rw [h0]
      exact zero_le

end QromOT.BatchOTq.Final
