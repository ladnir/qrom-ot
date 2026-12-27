import QromOT.Grouped.EightOffDiagMGF

/-! # Exact diagonal tilt for the 3/26/3 law -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix
open scoped BigOperators

def trit (i : Fin 32) : ℝ := if i.val < 3 then -1 else if i.val < 29 then 0 else 1

theorem trit_abs (i : Fin 32) : |trit i| ≤ 1 := by
  unfold trit
  split_ifs <;> norm_num

theorem trit_sum (f : ℝ → ℝ) :
    ∑ i, f (trit i) = 3*f (-1) + 26*f 0 + 3*f 1 := by
  have h : ∀ i : Fin 32, f (trit i) = (if i.val < 3 then f (-1) else 0) +
      (if 3 ≤ i.val ∧ i.val < 29 then f 0 else 0) + (if 29 ≤ i.val then f 1 else 0) := by
    intro i
    unfold trit
    split_ifs <;> first | omega | ring
  simp only [h,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  rw [show (univ.filter (fun i : Fin 32 => i.val < 3)).card = 3 by decide +kernel,
    show (univ.filter (fun i : Fin 32 => 3 ≤ i.val ∧ i.val < 29)).card = 26 by decide +kernel,
    show (univ.filter (fun i : Fin 32 => 29 ≤ i.val)).card = 3 by decide +kernel]
  norm_num

def normalizer (d : ℝ) := 13/16 + 3/16 * exp d
def active (d : ℝ) := 3/16 * exp d / normalizer d
def weight (d : ℝ) (i : Fin 32) := exp (d*(trit i)^2)/(32*normalizer d)

theorem normalizer_pos (d : ℝ) : 0 < normalizer d := by unfold normalizer; positivity

theorem proxy_tilt {d : ℝ} (hd : active d ≤ 21/100) : Proxy (weight d) trit (6/25) := by
  intro t
  rw [show 6/25*t^2/2 = 3/25*t^2 by ring]
  refine le_trans ?_ (ternary _ t hd)
  unfold weight
  rw [trit_sum (fun y => exp (d*y^2)/(32*normalizer d) * exp (t*y))]
  simp only [neg_sq,one_pow,mul_one,mul_neg,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero]
  apply le_of_eq
  rw [Real.cosh_eq]
  unfold active normalizer
  have hx := exp_pos d
  field_simp
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem diag_eq (d : ℝ) (u : I → Fin 32) :
    (∏ i, weight d (u i)) =
      exp (d * normSq (trit ∘ u)) / (32*normalizer d)^Fintype.card I := by
  simp only [weight,prod_div_distrib,← Real.exp_sum,prod_const,card_univ,normSq,
    Function.comp_apply,mul_sum]

theorem trit_bound {d α L : ℝ} (ht : active d ≤ 21/100)
    (ha : 0 < α) (hL : 0 < L) (hz : 2*(6/25)*α*L < 1)
    {A : Matrix I I ℝ} (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (hr : ∀ i, ∑ j, |A i j| ≤ L) :
    (𝔼 u : I → Fin 32, exp (d * normSq (trit ∘ u) + α * energy A (trit ∘ u))) ≤
      exp (Fintype.card I * log (normalizer d) + slope (6/25) α L * massSq A) := by
  have hn := normalizer_pos d
  have hw (i : Fin 32) : 0 ≤ weight d i := by unfold weight; positivity
  have H := offDiag (by norm_num) hw (proxy_tilt ht) ha hL hz hs hd hr
  rw [exp_add,Real.exp_natCast_mul,exp_log hn,Fintype.expect_eq_sum_div_card,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Finset.sum_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun u _ => le_of_eq ?_
  rw [exp_add,diag_eq,mul_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
