import QromOT.Grouped.EightCertCount

/-! # A certificate for the Chernoff exponent of one class of witnesses -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
namespace Calc


/-- Scaled upper bounds on the two log normalizers, two log determinant
remainders and the sign-walk logarithm. The last field is a lower bound
on the total saving in the exponential. -/
structure Entry where
  t : ℕ
  bh : ℕ
  rh : ℕ
  bt : ℕ
  rt : ℕ
  w : ℕ
  x : ℕ

namespace Entry

def g (e : Entry) (j : ℕ) := (1024*e.rh + 1536*e.rt) / (2*len j^2) + 1
def u (e : Entry) (j : ℕ) := (j-1)*2*e.g j

def good (e : Entry) (j s : ℕ) :=
  0 < e.t ∧ valid j (hed e.t) e.bh e.rh ∧ valid j (tap e.t) e.bt e.rt ∧
  s^2*e.u j < scale ∧ walkCap s (e.u j) ≤ 2^s*lower e.w ∧
  ((e.x+1024*e.bh+1536*e.bt)*(2*s)+j*e.w)*(21613*308) ≤
    unit*j*(21613*308 + (2701*308-1024)*e.t)*(2*s) ∧ 0 < lower e.x

instance (e : Entry) (j s : ℕ) : Decidable (e.good j s) := by unfold good; infer_instance

variable {j s : ℕ} {e : Entry}

theorem setup (h : 1 < j) (v : e.good j s) :
    Tilt j e.t ∧
    intercept j e.t ≤ 1024 * ((j:ℝ) * rate e.t / 308 + val e.bh) + 1536 * val e.bt ∧
    gradient j e.t ≤ val (e.g j) := by
  have ht := v.1
  have hh := valid_ok h v.2.1 (by unfold headScale rate; norm_num; positivity) (hed_up e.t)
  have hk := valid_ok h v.2.2.1 (by unfold tapeScale rate; positivity) (tap_up e.t)
  refine ⟨⟨by positivity,hh.1,hk.1⟩,?_,?_⟩
  · unfold intercept
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh.2.1) (by norm_num))
      (mul_le_mul_of_nonneg_left hk.2.1 (by norm_num))
  · have hl : 0 < len j := Nat.mul_pos (by omega) (by omega)
    have hp : (0:ℝ) < len j := by positivity
    have H := up (n:=1024*e.rh+1536*e.rt) (d:=2*len j^2) (by positivity)
    unfold gradient slope
    have eh := hh.2.2
    have et := hk.2.2
    rw [← len_cast h] at eh et ⊢
    unfold g val at *
    have hU := unit_pos
    rw [div_le_iff₀ (by positivity)] at H
    push_cast at H
    field_simp at eh et ⊢
    push_cast
    linarith only [eh,et,H]

theorem walk_check (h : 1 < j) (v : e.good j s) (hs : 0 < s) :
    signLoss j s (gradient j e.t) ≤ (j:ℝ) * val e.w / (2*s) := by
  have H := (setup h v).2.2
  have hu : (↑(j-1:ℕ) : ℝ)*(2*gradient j e.t) ≤ val (e.u j) := by
    rw [u,val_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    gcongr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (walk_ok hu v.2.2.2.1 v.2.2.2.2.1) (Nat.cast_nonneg j)) (by positivity)

theorem exponent (h : 1 < j) (v : e.good j s) (hs : 0 < s) :
    -(j:ℝ) - 2701*rate e.t*j + intercept j e.t + signLoss j s (gradient j e.t) ≤
      -val e.x := by
  refine (add_le_add (add_le_add le_rfl (setup h v).2.1) (walk_check h v hs)).trans ?_
  have H : (((e.x:ℝ)+1024*e.bh+1536*e.bt)*(2*s)+j*e.w)*(21613*308) ≤
      (unit:ℝ)*j*(21613*308 + (2701*308-1024)*e.t)*(2*s) := by
    norm_num only [show (2701:ℝ)*308-1024 = 830884 by norm_num]
    have hx := v.2.2.2.2.2.1
    norm_num only [show (2701:ℕ)*308-1024 = 830884 by decide] at hx
    exact_mod_cast hx
  have hu := unit_pos
  unfold val rate
  field_simp
  linarith only [H]

end Entry

end Calc

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
