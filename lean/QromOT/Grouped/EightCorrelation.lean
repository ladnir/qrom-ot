import QromOT.Grouped.EightBilinearMGF

/-! # The signed convolution and its autocorrelation

For a linear test of a negacyclic product, pair input coordinates whose
indices sum to the tested output, changing sign on wraparound. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix

abbrev Axis := Fin 512

def wrap (i j : Axis) : ℝ := if i.val + j.val < 512 then 1 else -1

theorem wrap_abs (i j : Axis) : |wrap i j| = 1 := by
  unfold wrap; split <;> norm_num

theorem wrap_sq (i j : Axis) : wrap i j * wrap i j = 1 := by
  unfold wrap; split <;> norm_num

theorem wrap_cocycle (i j d : Axis) :
    wrap i j * wrap (i+j) d = wrap j d * wrap i (j+d) := by
  have aux (k l : Axis) :
      (k+l).val = if k.val+l.val < 512 then k.val+l.val else k.val+l.val-512 := by
    rw [Fin.val_add]; split <;> omega
  unfold wrap
  rw [aux,aux]
  split_ifs <;> first | omega | norm_num

def conv (s : Axis → ℝ) : Matrix Axis Axis ℝ :=
  Matrix.of fun i j => wrap i j * s (i+j)

def corr (s : Axis → ℝ) (d : Axis) := ∑ i, s i * (wrap i d * s (i+d))

theorem gram (s : Axis → ℝ) (j d : Axis) :
    ((conv s)ᵀ * conv s) j (j+d) = wrap j d * corr s d := by
  rw [Matrix.mul_apply,corr,← Equiv.sum_comp (Equiv.addRight j) (fun i => s i * (wrap i d * s (i+d))),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [transpose_apply,conv,of_apply,Equiv.coe_addRight,← add_assoc]
  have H : wrap i (j+d) = wrap j d * (wrap i j * wrap (i+j) d) := by
    rw [wrap_cocycle,← mul_assoc,wrap_sq,one_mul]
  rw [H]
  linear_combination wrap j d * wrap (i+j) d * s (i+j) * s (i+j+d) * wrap_sq i j

theorem corr_zero (s : Axis → ℝ) : corr s 0 = normSq s := by
  unfold corr normSq
  refine sum_congr rfl fun i _ => ?_
  have e : wrap i 0 = 1 := ite_eq_left (by simp)
  rw [e,one_mul,add_zero,sq]

theorem sum_shift (i : Axis) (f : Axis → ℝ) : ∑ k, f (i+k) = ∑ k, f k :=
  Equiv.sum_comp (Equiv.addLeft i) f

theorem corr_sum (s : Axis → ℝ) : ∑ d, |corr s d| ≤ (∑ i, |s i|)^2 := by
  refine (sum_le_sum (fun d _ => abs_sum_le_sum_abs (fun i => s i * (wrap i d * s (i+d))) univ)).trans ?_
  rw [sum_comm,sq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [abs_mul,wrap_abs,one_mul,← mul_sum]
  rw [sum_shift i (fun d => |s d|)]

theorem corr_reverse (s : Axis → ℝ) (d : Axis) :
    corr s (-d) = wrap d (-d) * corr s d := by
  rw [corr,← Equiv.sum_comp (Equiv.addRight d),corr,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,add_neg_cancel_right]
  have e : wrap i 0 = 1 := ite_eq_left (by simp)
  have H := wrap_cocycle i d (-d)
  rw [add_neg_cancel,e,mul_one] at H
  rw [← H]
  linear_combination -(s (i+d) * s i * wrap (i+d) (-d)) * wrap_sq i d

def off (s : Axis → ℝ) (d : Axis) := if d = 0 then 0 else corr s d

def squareSum (s : Axis → ℝ) := ∑ d, off s d ^ 2

theorem corr_row (s : Axis → ℝ) {j : ℝ} (hs : normSq s = j) (i d : Axis) :
    interaction (conv s) j i (i+d) = wrap i d * off s d := by
  rw [interaction,Matrix.sub_apply,gram,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases e : d = 0
  · subst d
    have t : wrap i 0 = 1 := ite_eq_left (by simp)
    simp [off,t,corr_zero,hs]
  · simp [off,e]

theorem convolution_geometry (s : Axis → ℝ) {j : ℝ}
    (hs : normSq s = j) (hn : ∑ i, |s i| = j) :
    Geometry (conv s) j (j*(j-1)) (squareSum s) := by
  have diag (i : Axis) : interaction (conv s) j i i = 0 := by
    simpa [off] using corr_row s hs i 0
  refine ⟨?_,diag,?_,?_⟩
  · intro i
    simp only [conv,of_apply,abs_mul,wrap_abs,one_mul]
    rw [sum_shift i (fun k => |s k|),hn]
  · intro i
    rw [← sum_shift i]
    simp only [corr_row s hs,abs_mul,wrap_abs,one_mul]
    have hn' : 0 ≤ j := hn ▸ sum_nonneg (fun i _ => abs_nonneg (s i))
    have H (d : Axis) : |off s d| = |corr s d| - (if d = 0 then j else 0) := by
      by_cases e : d = 0
      · simp [off,e,corr_zero,hs,abs_of_nonneg hn']
      · simp [off,e]
    simp only [H,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    have k := corr_sum s
    rw [hn] at k
    linarith
  · have E (i : Axis) : ∑ j', interaction (conv s) j i j' ^ 2 = squareSum s := by
      rw [← sum_shift i]
      simp only [corr_row s hs,mul_pow,
        show ∀ d, wrap i d ^ 2 = 1 from fun d => by rw [sq,wrap_sq],one_mul,squareSum]
    simp only [massSq,E,sum_const,nsmul_eq_mul,card_univ]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
