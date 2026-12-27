import QromOT.Grouped.EightBins
import QromOT.Grouped.EightDyadic

/-! # Certifying the two diagonal tilts and determinant remainders -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
namespace Calc

theorem val_add (m n : ℕ) : val (m+n) = val m + val n := by
  rw [val,val,val,Nat.cast_add,add_div]

theorem val_mul (m n : ℕ) : val (m*n) = m * val n := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

theorem val_up (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ val (unit*n/d+1) := by
  unfold val
  have h := unit_pos
  rw [le_div_iff₀' h,← mul_div_assoc,← Nat.cast_mul]
  exact up hd

theorem rem_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
    remLog x ≤ remLog y := by
  have ht : 0 < 1-x := by linarith
  have hu : 0 < 1-y := by linarith
  have k := log_le_sub_one_of_pos (div_pos hu ht)
  rw [log_div hu.ne' ht.ne'] at k
  rw [div_sub_one ht.ne',le_div_iff₀ ht] at k
  have e : (1-y) - (1-x) ≤ (x-y)*(1-x) := by nlinarith
  have H := (le_div_iff₀ ht).mpr (k.trans e)
  rw [mul_div_cancel_right₀ _ ht.ne'] at H
  unfold remLog
  linarith only [H]

theorem rem_ok {z r : ℕ} (h : z < unit)
    (he : scale*unit ≤ (unit-z)*lower (r+z)) :
    remLog (val z) ≤ val r := by
  have hz : 0 < 1-val z := sub_pos.mpr (by
    rw [val,div_lt_one unit_pos]; exact_mod_cast h)
  have k : 1 ≤ (1-val z)*frac (lower (r+z)) := by
    have u := unit_pos
    have s := scale_pos
    have H : (scale:ℝ)*unit ≤ (unit-z:ℕ)*(lower (r+z):ℝ) := by exact_mod_cast he
    rw [Nat.cast_sub h.le] at H
    unfold val frac
    field_simp
    linarith
  have hx := k.trans (mul_le_mul_of_nonneg_left (lower_ok (r+z)) hz.le)
  have g := log_le_log one_pos hx
  rw [log_one,log_mul hz.ne' (exp_pos _).ne',log_exp,val_add] at g
  unfold remLog
  linarith only [g]

theorem norm_ok {x b : ℕ} (hx : x < scale)
    (ha : 237*upper x ≤ 273*scale)
    (hb : 13*scale + 3*upper x ≤ 16*lower b)
    {d : ℝ} (hd : d ≤ val x) :
    active d ≤ 21/100 ∧ log (normalizer d) ≤ val b := by
  have k := (exp_le_exp.mpr hd).trans (upper_ok hx)
  have hs := scale_pos
  have h₁ : 237*frac (upper x) ≤ 273 := by
    rw [frac,← mul_div_assoc,div_le_iff₀ hs]
    exact_mod_cast ha
  have h₂ : 13+3*frac (upper x) ≤ 16*frac (lower b) := by
    unfold frac
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    exact_mod_cast hb
  constructor
  · rw [active,div_le_iff₀ (normalizer_pos d)]
    unfold normalizer
    linarith
  · refine le_trans (Real.log_le_log (normalizer_pos d) ?_) (log_exp _).le
    exact le_trans (by unfold normalizer; linarith only [h₂,k] :
      normalizer d ≤ frac (lower b)) (lower_ok b)

def len (j : ℕ) := j*(j-1)
def tapNum (t : ℕ) := 884*t^2
def tapDen : ℕ := 21613^2
def hedNum (t : ℕ) := (21613^2+154^2-2)*t^2
def hedDen : ℕ := 24*154^2*21613^2
def tap (t : ℕ) := unit * tapNum t / tapDen + 1
def hed (t : ℕ) := unit * hedNum t / hedDen + 1
def rad (j a : ℕ) := 12*len j*a / 25 + 1

theorem tap_up (t : ℕ) : tapeScale t ≤ val (tap t) := by
  refine le_trans ?_ (val_up (tapNum t) tapDen (by decide))
  unfold tapNum tapDen tapeScale rate
  push_cast
  exact le_of_eq (by ring)

theorem hed_up (t : ℕ) : headScale t ≤ val (hed t) := by
  refine le_trans ?_ (val_up (hedNum t) hedDen (by decide))
  unfold hedNum hedDen headScale rate
  norm_num
  exact le_of_eq (by ring)

theorem len_cast {j : ℕ} (h : 1 < j) : (len j : ℝ) = radiusL j := by
  rw [len,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,radiusL]

def valid (j a b r : ℕ) : Prop :=
  j*a < scale ∧
  237*upper (j*a) ≤ 273*scale ∧
  13*scale + 3*upper (j*a) ≤ 16*lower b ∧
  rad j a < unit ∧
  scale*unit ≤ (unit-rad j a)*lower (r+rad j a)

instance (j a b r : ℕ) : Decidable (valid j a b r) := by unfold valid; infer_instance

theorem valid_ok {j a b r : ℕ} (h : 1 < j) (hc : valid j a b r) {α : ℝ} (hp : 0 < α)
    (ha : α ≤ val a) :
    Params j (radiusL j) α ∧ log (normalizer (α*j)) ≤ val b ∧
      remLog (2*(6/25)*α*radiusL j) ≤ val r := by
  obtain ⟨hx,hy,hb,hz,hr⟩ := hc
  have hd : α*j ≤ val (j*a) := by rw [val_mul,mul_comm]; gcongr
  have hn := norm_ok hx hy hb hd
  have hL : 0 < radiusL j := by
    have hj : (1:ℝ) < j := by exact_mod_cast h
    unfold radiusL; positivity
  have he : 2*(6/25)*α*radiusL j ≤ val (rad j a) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 2*(6/25))) hL.le).trans ?_
    rw [rad,val,val,← len_cast h]
    have hu := unit_pos
    have H := up (n:=12*len j*a) (d:=25) (by decide)
    rw [le_div_iff₀ hu]
    push_cast at H ⊢
    field_simp
    linarith
  have hs : val (rad j a) < 1 := by
    rw [val,div_lt_one unit_pos]
    exact_mod_cast hz
  exact ⟨⟨hp,hL,hn.1,he.trans_lt hs⟩,hn.2,(rem_mono (by positivity) he hs).trans (rem_ok hz hr)⟩

end Calc

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
