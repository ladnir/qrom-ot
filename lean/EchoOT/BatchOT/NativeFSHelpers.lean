module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Real-valued sums over finite probability mass functions

`NativeFSSearch`, `NativeFSRank` and `NativeFSProfiles` use these four facts. They were private
helpers of cslib's `FreshPair/TableOracle.lean`, which those files reached through `import all`.
Newer cslib dropped them, so this file states them once, with the same proofs.
-/

public section
namespace EchoOT.BatchOT

open Finset
open scoped BigOperators

/-- A point mass of a bind over a finite type, as a real sum. -/
theorem toReal_bind_apply {α γ : Type*} [Fintype α] (p : PMF α) (q : α → PMF γ) (x : γ) :
    ((p.bind q) x).toReal = ∑ a, (p a).toReal * ((q a) x).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top x)]
  simp only [ENNReal.toReal_mul]

/-- A real expectation under a bind is the outer expectation of the inner ones. -/
theorem sum_toReal_bind_mul {α γ : Type*} [Fintype α] [Fintype γ] (p : PMF α)
    (q : α → PMF γ) (F : γ → ℝ) :
    ∑ x, ((p.bind q) x).toReal * F x = ∑ a, (p a).toReal * ∑ x, ((q a) x).toReal * F x := by
  simp only [toReal_bind_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

/-- A real expectation under a pushforward is the expectation of the composite. -/
theorem sum_toReal_map_mul {α γ : Type*} [Fintype α] [Fintype γ] (p : PMF α)
    (f : α → γ) (F : γ → ℝ) :
    ∑ x, ((p.map f) x).toReal * F x = ∑ a, (p a).toReal * F (f a) := by
  classical
  rw [← PMF.bind_pure_comp, sum_toReal_bind_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp [PMF.pure_apply]
  · intro x _ hx
    simp [PMF.pure_apply, hx]
  · simp

/-- The real masses of a probability mass function on a finite type sum to `1`. -/
theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h, ENNReal.toReal_one]

end EchoOT.BatchOT
