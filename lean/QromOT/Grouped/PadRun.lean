module

public import QromOT.Grouped.PadGate

/-! # Adaptive quantum callers in the simultaneous pad comparison -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.PadSwap

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped BigOperators
open Finset

variable {a b : ℕ} {J L Y Ω W R : Type} [Wires W] [Fintype R] [DecidableEq R]
  (decode : Word a → Option (J × L)) (enc : J → L → Y → Word b)

abbrev Prog (a b : ℕ) (W : Type) := ProbOracleComp (QPorts W (WiresFor a b) (ReplyFor a b))
abbrev Init (W R : Type) [Wires W] [Fintype R] [DecidableEq R] :=
  DeviceState (Wires.card (W ⊕ Empty)) R Unit

/-- Run an adaptive caller on a fixed pad table from an arbitrary joint
quantum state. No measurement of its query addresses is performed. -/
def run (ρ : Init W R) (T : J → L → Y) (Z : Prog a b W Ω) : PMF Ω :=
  (ProbOracleComp.runWith (closedHandler (W ⊕ Empty))
    (Prod.fst <$> ((machine decode enc T).host W).runFrom Z T) ρ).map Prod.fst

variable [Fintype L] [AddCommGroup L] [DecidableEq L] [Nonempty (Shift L)]

theorem shift_bound (ρ : Init W R) (x : Source J L Y) (Z : Prog a b W Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) Z Q) :
    |(𝔼 n : Shift L, (run decode enc ρ (swap n x).2.1 Z true).toReal) -
      (run decode enc ρ x.2.1 Z true).toReal| ≤ Q * 2 / √(Fintype.card (Shift L)) := by
  have h := QMachine.gatesDifferUntil_runFrom R (coupled decode enc x.2.1)
    Z hq (sA := fun n => (swap n x).2.1) (sB := fun _ => x.2.1) ⟨x,rfl,rfl⟩
  have hd := h.abs_mean_le (by norm_num) {true} ρ
  simp only [PMF.toOuterMeasure_apply_singleton, sub_div, ← Fintype.expect_eq_sum_div_card,
    expect_const univ_nonempty] at hd
  exact hd

variable [Fintype J] [DecidableEq J] [Fintype Y] [Nonempty Y] [Fintype Ω]

/-- Conditional summands for each classical cut. The upper bound applies
to the *whole* caller and is not multiplied by the number of outcomes. -/
theorem pad_bound (ρ : Init W R) (keep : Ω → J → Bool)
    (f : Ω → (J → L → Y) → (J → Option L × Y) → ℝ)
    (Z : Source J L Y → Prog a b W Bool) {Q : ℕ}
    (hq : ∀ x, OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) (Z x) Q)
    (cut : ∀ x T, (run decode enc ρ T (Z x) true).toReal =
      ∑ ω, f ω T (fakeView (keep ω) x)) :
    |(𝔼 x : Source J L Y, ∑ ω, f ω x.2.1 (realView (keep ω) x.1 x.2.1)) -
      (𝔼 x : Source J L Y, ∑ ω, f ω x.2.1 (fakeView (keep ω) x))| ≤
        Q * 2 / √(Fintype.card (Shift L)) := by
  have hm (x : Source J L Y) := shift_bound decode enc ρ x (Z x) (hq x)
  have hb := (abs_expect_le univ (fun x : Source J L Y =>
    (𝔼 n : Shift L, (run decode enc ρ (swap n x).2.1 (Z x) true).toReal) -
      (run decode enc ρ x.2.1 (Z x) true).toReal)).trans
    (expect_le univ_nonempty (fun x _ => hm x))
  simp only [cut, expect_sub_distrib] at hb
  rw [expect_comm] at hb
  simp only [relabel, expect_const univ_nonempty] at hb
  exact hb

end QromOT.BatchOT.Grouped.PadSwap
