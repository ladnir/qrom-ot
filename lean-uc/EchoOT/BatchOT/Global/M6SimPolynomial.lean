import EchoOT.BatchOT.Global.M6SimInitialization
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Uniform polynomial envelopes for the simulator's typed counts -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimPolynomial

open Cslib EchoOT.BatchOTq M6SimBudget M6SimInitialization

variable (P : ℕ → Params)

/-- The dimensions used by the typed instruction counts. -/
structure Dimensions : Prop where
  rows : PolynomiallyBounded (fun k => Fintype.card (P k).Row)
  checks : PolynomiallyBounded (fun k => Fintype.card (P k).Check)
  outputs : PolynomiallyBounded (fun k => (P k).n)

theorem branchCalls_poly (h : Dimensions P) (C : ℕ → Finset (Fin 2)) :
    PolynomiallyBounded (fun k => branchCalls (P k) (C k)) := by
  have hrows := h.rows
  have hchecks := h.checks
  have hout := h.outputs
  have hb : PolynomiallyBounded (fun k => M6SimHonest.activationBudget (P k) +
      M6SimSender.activationBudget (P k) + M6SimReceiver.activationBudget (P k)) := by
    dsimp [M6SimHonest.activationBudget, M6SimHonest.viewBudget, M6SimSender.activationBudget,
      M6SimSender.firstBudget, M6SimSender.responseBudget, M6SimSender.payloadBudget,
      M6SimReceiver.activationBudget, M6SimReceiver.coreBudget]
    fun_prop
  refine hb.mono_of_le fun k => ?_
  dsimp only [branchCalls]
  split_ifs <;> omega

theorem branchEntries_poly (h : Dimensions P) (C : ℕ → Finset (Fin 2)) :
    PolynomiallyBounded (fun k => branchEntries (P k) (C k)) := by
  have hb : PolynomiallyBounded (fun k => 4 * Fintype.card (P k).Row + 1) :=
    ((PolynomiallyBounded.const 4).mul h.rows).add (PolynomiallyBounded.const 1)
  refine hb.mono_of_le fun k => ?_
  dsimp only [branchEntries]
  split_ifs <;> omega

theorem branchBudget_poly (h : Dimensions P) (C : ℕ → Finset (Fin 2)) (c : Charge) :
    PolynomiallyBounded (fun k => branchBudget (P k) (C k) c) := by
  cases c with
  | imports | evaluations => exact branchCalls_poly P h C
  | entries => exact branchEntries_poly P h C

theorem initBudget_poly (h : Dimensions P) (C : ℕ → Finset (Fin 2)) {e seed : ℕ → ℕ}
    (he : PolynomiallyBounded e) (hk : PolynomiallyBounded seed) :
    PolynomiallyBounded (fun k => initBudget (P k) (e k) (seed k) (C k)) := by
  have hrows := h.rows
  have hchecks := h.checks
  have hout := h.outputs
  have hb : PolynomiallyBounded (fun k =>
      (Fintype.card (P k).Row * e k + 11) +
      (Fintype.card ((P k).Row × ZMod 2) * seed k + 1) +
      max (Fintype.card (P k).Row * e k + 7) (M6SimReceiver.coreBudget (P k))) := by
    simp only [Fintype.card_prod, ZMod.card, M6SimReceiver.coreBudget]
    fun_prop
  refine hb.mono_of_le fun k => ?_
  dsimp only [initBudget]
  split_ifs <;> omega

/-- A single polynomial bounds all activations and all corruption sets when
the outer participant's schedule and direct-port budgets have such bounds. -/
theorem simulatorBudget_poly (h : Dimensions P) (C : ℕ → Finset (Fin 2)) (c : Charge)
    {schedule direct : ℕ → ℕ}
    (hs : PolynomiallyBounded schedule) (hd : PolynomiallyBounded direct) :
    PolynomiallyBounded (fun k => schedule k * branchBudget (P k) (C k) c + direct k) :=
  (hs.mul (branchBudget_poly P h C c)).add hd

end EchoOT.BatchOT.Global.M6SimPolynomial
