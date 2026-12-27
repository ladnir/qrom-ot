import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import QromOT.Grouped.EightTernaryMGF

/-! # Quadratic exponential moments from linear ones

A scalar Gaussian integral lets us eliminate one coordinate at a time.
The underlying law is finite and does not have to be Gaussian. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open MeasureTheory

theorem complete_sq {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ => exp (-a * x^2 + b*x + c)) ∧
      (∫ x : ℝ, exp (-a * x^2 + b*x + c)) = exp (c + b^2/(4*a)) * √(π/a) := by
  have h : (fun x : ℝ => exp (-a * x^2 + b*x + c)) =
      (fun x : ℝ => exp (c + b^2/(4*a)) * exp (-a * (x-b/(2*a))^2)) := by
    ext x
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [h]
  refine ⟨((integrable_exp_neg_mul_sq ha).comp_sub_right _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => exp (-a*x^2)),
    integral_gaussian]

variable {Ω : Type} [Fintype Ω]

/-- Finite weights normalized through the exponential moment bound at zero. -/
def Proxy (w x : Ω → ℝ) (v : ℝ) : Prop :=
  ∀ t : ℝ, ∑ i, w i * exp (t * x i) ≤ exp (v * t^2 / 2)

theorem Proxy.quadratic {w x : Ω → ℝ} {v : ℝ} (h : Proxy w x v)
    {d : ℝ} (hd : 0 ≤ d) (c : ℝ) (ha : 0 < 1-2*v*d) :
    ∑ i, w i * exp (d * (x i)^2 + c * x i) ≤
      exp (v*c^2 / (2*(1-2*v*d))) / √(1-2*v*d) := by
  let f (i : Ω) (z : ℝ) := w i * exp (-1*z^2 + (2*√d*x i)*z + c*x i)
  have hf (i : Ω) := complete_sq (a:=1) one_pos (2*√d*x i) (c*x i)
  have hg := complete_sq ha (2*v*c*√d) (v*c^2/2)
  have hfi : ∀ i ∈ univ, Integrable (f i) := fun i _ => (hf i).1.const_mul _
  have H := integral_mono (integrable_finsetSum _ hfi) hg.1 (by
    intro z
    change ∑ i, f i z ≤ exp _
    calc
      _ = exp (-z^2) * ∑ i, w i * exp ((2*√d*z+c)*x i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold f
        rw [mul_left_comm (exp _),← exp_add]
        congr 2
        ring
      _ ≤ _ := by
        refine le_trans (mul_le_mul_of_nonneg_left (h _) (exp_pos _).le) ?_
        rw [← exp_add]
        apply le_of_eq
        congr 1
        linear_combination 2*v*z^2 * Real.sq_sqrt hd)
  rw [hg.2,integral_finsetSum _ hfi] at H
  have eq (i : Ω) : (∫ z, f i z) = w i * exp (d * (x i)^2 + c * x i) * √π := by
    unfold f
    rw [integral_const_mul,(hf i).2,div_one,← mul_assoc]
    congr 3
    linear_combination (x i)^2 * Real.sq_sqrt hd
  have eq' : v*c^2/2 + (2*v*c*√d)^2/(4*(1-2*v*d)) = v*c^2/(2*(1-2*v*d)) := by
    rw [mul_pow _ (√d), Real.sq_sqrt hd]
    have k : 1 - v * 2 * d ≠ 0 := by linarith
    field_simp
    ring
  simp only [eq,← sum_mul,eq',Real.sqrt_div pi_pos.le] at H
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos pi_pos)
  convert H using 1
  ring

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
