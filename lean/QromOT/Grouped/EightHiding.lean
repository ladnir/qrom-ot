module

public import QromOT.Grouped.EightRounding

/-! # Numerical marginal hiding for a balanced target product

This is a mean square over the target key and offset. It does not assume
uniformity of the sibling tails or condition on a successful decode.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib.Probability.PMF MarginalCoupling
open scoped BigOperators Classical

set_option exponentiation.threshold 3500
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 700000

theorem tape_rate : ((154:ℝ)^1024 * 2^3296) * collisionProbability Tape.law ≤
    (2:ℝ)⁻¹ ^ 431 := by
  rw [Tape.collision,div_pow,← mul_div_assoc,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : (154:ℕ)^1024 * 2^3296 * (2*103^2+1)^1536 * 2^431 ≤ (3*103^3)^1536 := by
    decide +kernel
  exact_mod_cast h

abbrev Main := Fin 1536 → ZMod 21613

variable {G C D K : Type} [Fintype K] [Nonempty K] [Fintype C]
    (order : G → Digit ≃ Option Other) (parity : Seed → Parity)
    (draw : K → Draw D G (C × Jitter) Head) (t : Kept D G) (i : G) (j : Other)

/-- The input to the rounding step is a product plus offset. For good
matrices only pairs that share all sibling observations need to be balanced. -/
theorem marginal_square (coins : PMF C) (main : C → Main) (law : coins.map main = Tape.law)
    (side : C → Siblings Head ((order i).symm (some j)))
    (fixed : ∀ k x r, siblings ((order i).symm (some j))
      (sample order parity (draw k) t i (x,r)).1 = side x)
    (product : C → K → FieldVector)
    (rounds : ∀ k x r, target order draw t i j k (x,r) = roundTail (product x k) r)
    (good : ∀ x y, main x ≠ main y → side x = side y → Balanced (product x) (product y)) :
    let p := reveal coins (fun _ => uniformOfFintype Jitter)
    average (uniformOfFintype K) (fun k =>
      GroupLaw.error (p.map (sample order parity (draw k) t i)) j ^ 2) ≤ (2:ℝ)⁻¹ ^ 431 := by
  intro p
  have hm : p.map (main ∘ Prod.fst) = Tape.law := by
    rw [← PMF.map_comp]
    unfold p
    rw [reveal_fst,law]
  refine (coordinate order parity draw t i j p (uniformOfFintype K)
    (main ∘ Prod.fst) (side ∘ Prod.fst) (fun k x => fixed k x.1 x.2) ?_).trans ?_
  swap
  · rw [hm]
    exact tape_rate
  apply TailMoment.rounded
  intro x y hx hxy
  simp only [rounds,Equiv.apply_eq_iff_eq]
  exact (pairAverage _ _ (good x y hx hxy)).le

end QromOT.BatchOT.Grouped.Eight
