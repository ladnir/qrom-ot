import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Kernel-evaluable dyadic enclosures for positive exponentials -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
namespace Calc

def bits : ℕ := 36
def unit : ℕ := 2^52
def scale : ℕ := unit * 2^bits
def val (n : ℕ) : ℝ := n / (unit:ℝ)
def frac (n : ℕ) : ℝ := n / (scale:ℝ)

def lo : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => lo n x ^ 2 / scale

def hi : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => hi n x ^ 2 / scale + 1

def lower (x : ℕ) := lo bits (scale + x)
def upper (x : ℕ) := hi bits (scale^2 / (scale - x) + 1)

theorem unit_pos : 0 < (unit:ℝ) := by exact_mod_cast (by decide : 0 < unit)
theorem scale_pos : 0 < (scale:ℝ) := by exact_mod_cast (by decide : 0 < scale)

theorem frac_le (n : ℕ) : frac (n/scale) ≤ (n:ℝ)/scale^2 := by
  have h := scale_pos
  unfold frac
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ h).mpr (by
    exact_mod_cast Nat.div_mul_le_self n scale)) h.le

theorem up {n d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ ↑(n/d+1) := by
  rw [div_le_iff₀' (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

theorem frac_up (n : ℕ) : (n:ℝ)/scale^2 ≤ frac (n/scale+1) := by
  unfold frac
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right (up (by decide : 0 < scale)) scale_pos.le

theorem lo_le (n x : ℕ) : frac (lo n x) ≤ (frac x)^(2^n) := by
  induction n with
  | zero => simp [lo]
  | succ n ih =>
    rw [lo,pow_succ 2 n,pow_mul]
    refine (frac_le _).trans (le_trans ?_ (pow_le_pow_left₀
      (show 0 ≤ frac (lo n x) by unfold frac; positivity) ih 2))
    rw [Nat.cast_pow,frac,div_pow]

theorem hi_ge (n x : ℕ) : (frac x)^(2^n) ≤ frac (hi n x) := by
  induction n with
  | zero => simp [hi]
  | succ n ih =>
    rw [hi,pow_succ 2 n,pow_mul]
    refine (pow_le_pow_left₀ (show 0 ≤ frac x ^ (2^n) by unfold frac; positivity)
      ih 2).trans (le_trans ?_ (frac_up _))
    rw [Nat.cast_pow,frac,div_pow]

theorem lower_ok (x : ℕ) : frac (lower x) ≤ exp (val x) := by
  have h := scale_pos
  have e : (2^bits:ℕ) * (x / (scale:ℝ)) = val x := by
    unfold val scale
    push_cast
    have := unit_pos
    field_simp
  refine (lo_le bits _).trans ((pow_le_pow_left₀
    (show 0 ≤ frac (scale + x) by unfold frac; positivity)
    (show frac (scale+x) ≤ exp (x / (scale:ℝ)) by
      rw [frac,Nat.cast_add,add_div,div_self h.ne',add_comm]
      exact Real.add_one_le_exp _) _).trans ?_)
  rw [← exp_natCast_mul,e]

theorem upper_ok {x : ℕ} (hx : x < scale) : exp (val x) ≤ frac (upper x) := by
  have h := scale_pos
  have e : (2^bits:ℕ) * (x / (scale:ℝ)) = val x := by
    unfold val scale
    push_cast
    have := unit_pos
    field_simp
  have h' : 0 < (scale:ℝ) - x := sub_pos.mpr (by exact_mod_cast hx)
  have base : exp (x/(scale:ℝ)) ≤ frac (scale^2/(scale-x)+1) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (up (Nat.sub_pos_of_lt hx)) h.le)
    rw [Nat.cast_pow,Nat.cast_sub hx.le]
    have u := Real.add_one_le_exp (-(x/(scale:ℝ)))
    rw [exp_neg] at u
    have hp := exp_pos (x/(scale:ℝ))
    field_simp at u ⊢
    linarith
  rw [← e,exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le base _).trans (hi_ge bits _)

end Calc

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
