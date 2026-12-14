/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the cslib-frontier LICENSE.

The weighted measurement lemma and its direct-sum proof are adapted from
CslibFrontier/Computability/QueryComplexity/Quantum/ValueQueryUpdate.lean
at cslib-frontier revision 8a2e2cc00d8ad14eaddfbe11c97f21092e815cb1.
-/

module

public import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Tactic.Linarith

/-!
# Acceptance after a measured prefix

Each branch vector contains its own measurement amplitude. The nonnegative weights
can account for additional classical randomness. Normalization is required only
after summing over all branches. A continuation can depend on the branch label,
including the classical history and the current oracle table.
-/

public section

namespace EchoOT.RefreshDistance

open Cslib.Quantum Finset
open scoped NNReal

/-- The difference of total acceptance probabilities is bounded by the weighted
root-mean-square distance of the branch vectors. -/
theorem abs_weighted_measureProb_sub_le {J κ : Type*} [Fintype J] [Fintype κ]
    (w : J → ℝ≥0) (a b : J → EuclideanSpace ℂ κ) (accept : J → Finset κ)
    (ha : ∑ j, (w j : ℝ) * ‖a j‖ ^ 2 = 1) (hb : ∑ j, (w j : ℝ) * ‖b j‖ ^ 2 = 1) :
    |(∑ j, (w j : ℝ) * measureProb (a j) (accept j)) -
      ∑ j, (w j : ℝ) * measureProb (b j) (accept j)| ≤
      Real.sqrt (∑ j, (w j : ℝ) * ‖a j - b j‖ ^ 2) := by
  classical
  let pack (u : J → EuclideanSpace ℂ κ) : EuclideanSpace ℂ (J × κ) :=
    WithLp.toLp 2 fun jk => (Real.sqrt (w jk.1) : ℂ) * (u jk.1).ofLp jk.2
  let event (S : J → Finset κ) := univ.filter fun jk : J × κ => jk.2 ∈ S jk.1
  have mass (u : J → EuclideanSpace ℂ κ) (S : J → Finset κ) :
      measureProb (pack u) (event S) = ∑ j, (w j : ℝ) * measureProb (u j) (S j) := by
    simp only [pack, event, measureProb, sum_filter, Fintype.sum_prod_type,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (w _).coe_nonneg, mul_sum]
    exact sum_congr rfl fun j _ => by simp
  have normsq (u : J → EuclideanSpace ℂ κ) : ‖pack u‖ ^ 2 = ∑ j, (w j : ℝ) * ‖u j‖ ^ 2 := by
    simpa [event, measureProb_univ] using mass u (fun _ => univ)
  have normalized (u : J → EuclideanSpace ℂ κ) (hu : ∑ j, (w j : ℝ) * ‖u j‖ ^ 2 = 1) :
      ‖pack u‖ = 1 := by nlinarith [normsq u, norm_nonneg (pack u)]
  have sub : pack a - pack b = pack (fun j => a j - b j) :=
    PiLp.ext fun ⟨_, _⟩ => by simp [pack, mul_sub]
  have h := abs_measureProb_sub_le_norm_sub (normalized a ha) (normalized b hb) (event accept)
  rw [mass, mass, sub] at h
  simpa only [← normsq, Real.sqrt_sq (norm_nonneg _)] using h

/-- Applying the same isometric continuation to both vectors of each branch
preserves the distance on the right, even for a label-dependent acceptance event. -/
theorem abs_weighted_post_sub_le {J B κ : Type*} [Fintype J] [Fintype B] [Fintype κ]
    (w : J → ℝ≥0) (a b : J → EuclideanSpace ℂ B)
    (post : J → EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (accept : J → Finset κ)
    (ha : ∑ j, (w j : ℝ) * ‖a j‖ ^ 2 = 1) (hb : ∑ j, (w j : ℝ) * ‖b j‖ ^ 2 = 1) :
    |(∑ j, (w j : ℝ) * measureProb (post j (a j)) (accept j)) -
      ∑ j, (w j : ℝ) * measureProb (post j (b j)) (accept j)| ≤
      Real.sqrt (∑ j, (w j : ℝ) * ‖a j - b j‖ ^ 2) := by
  simpa only [← map_sub, LinearIsometry.norm_map] using
    abs_weighted_measureProb_sub_le w (fun j => post j (a j)) (fun j => post j (b j)) accept
      (by simpa only [LinearIsometry.norm_map] using ha)
      (by simpa only [LinearIsometry.norm_map] using hb)

end EchoOT.RefreshDistance
