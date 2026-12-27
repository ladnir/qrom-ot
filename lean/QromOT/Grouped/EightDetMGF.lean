import QromOT.Grouped.EightVectorMGF
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A trace-sensitive determinant estimate -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix
open scoped Matrix

def remLog (x : ℝ) := -log (1-x) - x

private theorem rem_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x^n * x^2 / ((↑(n+1 : ℕ) : ℝ)+1)) (remLog x) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hx)
  simpa [remLog,← Nat.add_assoc,show ∀ n : ℕ, n+1+1=n+2 from fun _ => rfl,
    pow_add] using h

theorem rem_le {x z : ℝ} (hz : 0 < z) (hz' : z < 1) (hx : |x| ≤ z) :
    remLog x ≤ remLog z / z^2 * x^2 := by
  have t := (rem_sum (by rwa [abs_of_pos hz] : |z| < 1)).mul_left (x^2/z^2)
  rw [show remLog z / z^2 * x^2 = x^2/z^2 * remLog z by ring]
  refine hasSum_le (fun i => ?_) (rem_sum (hx.trans_lt hz')) t
  have k : x^i ≤ z^i := (le_abs_self _).trans (by rw [abs_pow]; gcongr)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right k (sq_nonneg x)) (by positivity)) ?_
  apply le_of_eq
  field_simp

variable {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℝ}

theorem radius {z : ℝ} (h : P.IsHermitian) (hd : ∀ i, P i i = 1)
    (hr : ∀ i, ∑ j ∈ univ.erase i, |P i j| ≤ z) (i : I) :
    |1 - h.eigenvalues i| ≤ z := by
  have t := h.eigenvalues_mem_spectrum_real i
  rw [← spectrum_mulVecLin] at t
  obtain ⟨j,hj⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_iff_mem_spectrum.mpr t)
  rw [mem_closedBall_iff_norm',hd] at hj
  simp only [Real.norm_eq_abs] at hj
  exact hj.trans (hr j)

theorem energy_trace (h : P.IsHermitian) :
    ∑ i, (1-h.eigenvalues i)^2 = ((1-P)*(1-P)).trace := by
  let φ := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  let D : Matrix I I ℝ := diagonal h.eigenvalues
  have H : φ D = P := by simpa [φ,D] using h.spectral_theorem.symm
  have H' : φ ((1-D)*(1-D)) = (1-P)*(1-P) := by rw [map_mul,map_sub,map_one,H]
  rw [← H']
  have tr (M : Matrix I I ℝ) : (φ M).trace = M.trace := by
    unfold φ
    rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle]
    simp
  rw [tr,show 1-D = diagonal (fun i => 1-h.eigenvalues i) by
    ext i j; by_cases e : i = j <;> simp [D,e],
    diagonal_mul_diagonal,trace_diagonal]
  simp only [sq]

theorem det_bound {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (h : P.IsHermitian) (hd : ∀ i, P i i = 1) (hr : ∀ i, ∑ j ∈ univ.erase i, |P i j| ≤ z) :
    P.PosDef ∧ 1 / √P.det ≤ exp (remLog z / (2*z^2) * ((1-P)*(1-P)).trace) := by
  have he (i : I) : 0 < h.eigenvalues i := by
    have H := (abs_le.mp (radius h hd hr i)).2
    linarith
  have hp := h.posDef_iff_eigenvalues_pos.mpr he
  refine ⟨hp, ?_⟩
  have Eq : (∑ i, (1 - h.eigenvalues i)) = 0 := by
    rw [sum_sub_distrib]
    have E := h.trace_eq_sum_eigenvalues
    simp only [trace,diag_apply,hd,RCLike.ofReal_real_eq_id, id_eq] at E
    exact sub_eq_zero.mpr E
  have H := sum_le_sum (s:=univ) (fun i _ => rem_le hz hz' (radius h hd hr i))
  simp only [remLog,sub_sub_cancel,sum_sub_distrib,Eq,sub_zero,sum_neg_distrib,
    ← mul_sum,energy_trace h] at H
  have ht : 0 < P.det := hp.det_pos
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),log_div one_ne_zero
    (Real.sqrt_pos_of_pos ht).ne',log_one,log_sqrt ht.le,log_exp,h.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [log_prod (fun i _ => (he i).ne')]
  rw [show remLog z / (2*z^2) = remLog z / z^2 / 2 by ring]
  unfold remLog
  linarith only [H]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
