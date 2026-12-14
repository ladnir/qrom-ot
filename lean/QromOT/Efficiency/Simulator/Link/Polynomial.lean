import QromOT.Efficiency.Simulator.Link.Initialization
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Uniform polynomial envelopes for the simulator's typed counts -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSimPolynomial

open Cslib QromOT.BatchOTq CertifiedSimBudget CertifiedSimInitialization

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
  have hb : PolynomiallyBounded (fun k => CertifiedSimHonest.activationBudget (P k) +
      CertifiedSimSender.activationBudget (P k) + CertifiedSimReceiver.activationBudget (P k)) := by
    dsimp [CertifiedSimHonest.activationBudget, CertifiedSimHonest.viewBudget, CertifiedSimSender.activationBudget,
      CertifiedSimSender.firstBudget, CertifiedSimSender.responseBudget, CertifiedSimSender.payloadBudget,
      CertifiedSimReceiver.activationBudget, CertifiedSimReceiver.coreBudget]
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
      max (Fintype.card (P k).Row * e k + 7) (CertifiedSimReceiver.coreBudget (P k))) := by
    simp only [Fintype.card_prod, ZMod.card, CertifiedSimReceiver.coreBudget]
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

end QromOT.BatchOT.Global.CertifiedSimPolynomial
