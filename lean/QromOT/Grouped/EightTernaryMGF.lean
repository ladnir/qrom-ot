import QromOT.Grouped.EightUniformMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A subgaussian proxy for tilted ternary coefficients -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

private theorem coefficients {i : ℕ} (hi : 4 ≤ i) :
    (21:ℝ)/100 * i.factorial ≤ (3/25:ℝ)^i * (2*i).factorial := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega, Nat.factorial_succ (2*i+1),
      Nat.factorial_succ (2*i),Nat.factorial_succ i, pow_succ]
    push_cast
    have h : (4:ℝ) ≤ i := by exact_mod_cast hi
    calc
      _ = (i + 1:ℝ) * (21/100 * i.factorial) := by ring
      _ ≤ (i + 1:ℝ) * ((3/25:ℝ)^i * (2*i).factorial) := by gcongr
      _ ≤ _ := by
        have e : (i:ℝ)+1 ≤ 3/25 * (2*i+1+1) * (2*i+1) := by nlinarith
        have h' := mul_le_mul_of_nonneg_right e
          (show 0 ≤ (3/25:ℝ)^i * (2*i).factorial by positivity)
        linarith only [h']

private theorem leading (x : ℝ) :
    1 + 21/100 * ((∑ n ∈ range 5, x^(2*n) / ↑(2*n).factorial) - 1) ≤
      ∑ n ∈ range 5, (3/25 * x^2)^n / ↑n.factorial := by
  norm_num [sum_range_succ]
  rw [← sub_nonneg]
  convert (show 0 ≤ x^2 * ((2059:ℝ)/600000000 * x^2 * (x^2-12)^2 +
    2951/37500000 * (x^2-38328/2951)^2 + 15908493/9221875000) from by positivity) using 1
  ring

theorem ternary (p x : ℝ) (hp : p ≤ 21/100) :
    1 + p * (cosh x - 1) ≤ exp (3/25 * x^2) := by
  have he := NormedSpace.expSeries_div_hasSum_exp (3/25 * x^2)
  rw [← Real.exp_eq_exp_ℝ] at he
  have ht := hasSum_nat_add_iff' 5 |>.mpr he
  have hc := ((hasSum_nat_add_iff' 5).mpr (Real.hasSum_cosh x)).mul_left (21/100)
  have h : 21/100 * (cosh x - (∑ n ∈ range 5, x^(2*n) / ↑(2*n).factorial)) ≤
      exp (3/25*x^2) - ∑ n ∈ range 5, (3/25 * x^2)^n / ↑n.factorial := by
    refine hasSum_le (fun j => ?_) hc ht
    let i := j+5
    have h := coefficients (show 4 ≤ i by unfold i; omega)
    change 21/100 * (x^(2*i) / ↑(2*i).factorial) ≤ (3/25*x^2)^i / ↑i.factorial
    rw [pow_mul,mul_pow,← mul_div_assoc,← div_mul_eq_mul_div,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (by rwa [div_le_div_iff₀ (by positivity) (by positivity)])
      (by positivity)
  linarith [leading x,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (one_le_cosh x))]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
