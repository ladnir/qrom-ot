import QromOT.Grouped.DualRank
import CslibFrontier.Probability.StatisticalDistance

/-! # Average extraction from a source of bounded Walsh mass

The coefficient bound is on the subnormalized source. Its total mass is
the probability of passing the sender checks.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


open Cslib.Probability Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {J : Type} [Fintype J] [DecidableEq J]
def bias (μ : PMF (Cube J)) (w : Cube J) :=
  ∑ y, (μ y).toReal * sgn (w ⬝ᵥ y)

theorem dist_bias (μ : PMF (Cube J)) :
    (2 * dist μ (𝒰 (Cube J)))^2 ≤ ∑ w ∈ univ.erase 0, bias μ w ^ 2 := by
  have h := dist_uniform_sq_le μ
  rw [collisionProbability_eq_sum, ← parseval (fun x => (μ x).toReal)] at h
  change _ ≤ (∑ w, bias μ w ^ 2) - 1 at h
  rw [← add_sum_erase _ _ (mem_univ 0)] at h
  have h0 : bias μ 0 = 1 := by simp [bias, sum_toReal]
  rw [h0] at h
  linarith

theorem dist_power (μ : PMF (Cube J)) (p r : ℝ) (h₁ : 1 ≤ p) (h₂ : p ≤ 2) (hr : 0 ≤ r) :
    (2 * r * dist μ (𝒰 (Cube J)))^p ≤ ∑ w ∈ univ.erase 0, |r * bias μ w| ^ p := by
  have h : (2 * r * dist μ (𝒰 (Cube J)))^2 ≤ ∑ w ∈ univ.erase 0, (r * bias μ w)^2 := by
    simp_rw [mul_pow, ← mul_sum]
    simpa only [mul_pow,mul_left_comm,mul_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left (dist_bias μ) (sq_nonneg r)
  have e (x : ℝ) : (x^2)^(p/2) = |x|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), show 2 * (p/2) = p by ring]
  have hh := (Real.rpow_le_rpow (sq_nonneg _) h (by linarith : 0 ≤ p/2)).trans
    (Real.rpow_sum_le_sum_rpow _ (fun _ _ => sq_nonneg _) (by linarith) (by linarith))
  simp_rw [e] at hh
  rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * r * dist μ (𝒰 (Cube J)))] at hh

variable {n d : ℕ} {U X : Type} [Fintype U] [Fintype X] [Nonempty X]
  (B : OutputFamily n d U) (x : X → Raw n d) (f : Raw n d → ℝ)

def Represents {I : Type} [Fintype I] [DecidableEq I] (x : X → Cube I) (f : Cube I → ℝ) :=
  ∀ g : Cube I → ℝ, ∑ y, f y * g y = ∑ a, g (x a)

def rate (X I : Type) [Fintype X] [Fintype I] [DecidableEq I] : ℝ :=
  (Fintype.card X : ℝ) / Fintype.card (Cube I)

theorem mapped (hx : Represents x f) (u : U) (σ w : Bits n) :
    |rate X (Fin n ⊕ Fin d) * bias ((𝒰 X).map fun a => σ + B.map u (x a)) w| =
      |coeff f (tr (B.map u) w)| := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  unfold bias rate coeff
  rw [sum_map_mul, hx]
  simp only [dotProduct_add, sgn_add, uniformOfFintype_apply,ENNReal.toReal_inv,
    ENNReal.toReal_natCast, dot_tr, ← mul_sum]
  rw [show (Fintype.card X : ℝ) / (Fintype.card (Cube (Fin n ⊕ Fin d)) : ℝ) * ((Fintype.card X : ℝ)⁻¹ * (sgn (w ⬝ᵥ σ) * ∑ a, sgn (w ⬝ᵥ B.map u (x a)))) =
    sgn (w ⬝ᵥ σ) * ((Fintype.card (Cube (Fin n ⊕ Fin d)) : ℝ)⁻¹ *
    ∑ a, sgn (w ⬝ᵥ B.map u (x a))) from by field_simp]
  rw [abs_mul,abs_sgn,one_mul]

end QromOT.BatchOT.Grouped.Walsh
