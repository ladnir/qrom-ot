import QromOT.Grouped.EightCertTilt
import Mathlib.Data.Nat.Choose.Sum

/-! # Integer certificates for the fair-sign walk -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
namespace Calc


def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def binom (n k : ℕ) := n.descFactorial k / k.factorial

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  rw [binom,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem walk_sum (a : ℝ) (s : ℕ) (x : ℝ) :
    (2:ℝ)^s * walk a s x =
      ∑ i ∈ range (s+1), (s.choose i : ℝ) * exp (a*(x + i - (↑(s-i) : ℝ))^2) := by
  induction s generalizing x with
  | zero => simp [walk]
  | succ s ih =>
    rw [walk,pow_succ,show (2:ℝ)^s * 2 * ((walk a s (x+1) + walk a s (x-1))/2) =
      2^s * walk a s (x-1) + 2^s * walk a s (x+1) by ring,ih,ih]
    rw [Finset.sum_choose_succ_mul (fun i k => exp (a*(x+i-(k:ℝ))^2))]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
    · have h : s+1-i = s-i+1 := by rw [mem_range] at hi; omega
      rw [h,Nat.cast_add,Nat.cast_one]
      ring_nf
    · push_cast
      ring_nf

def arg (u i k : ℕ) := (i-k+(k-i))^2 * u

def walkCap (s u : ℕ) :=
  total (fun i => binom s i * upper (arg u i (s-i))) (s+1)

theorem arg_le (u s i : ℕ) (h : i ≤ s) : arg u i (s-i) ≤ s^2 * u := by
  unfold arg
  gcongr
  omega

theorem arg_ok (u i k : ℕ) :
    val (arg u i k) = val u * ((i:ℝ)-(k:ℝ))^2 := by
  rw [arg,val_mul,Nat.cast_pow,mul_comm]
  rcases le_total i k with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_sq_comm]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

theorem walk_ok {u w s : ℕ} {a : ℝ} (hu : a ≤ val u) (hm : s^2*u < scale)
    (hw : walkCap s u ≤ 2^s*lower w) :
    log (walk a s 0) ≤ val w := by
  refine le_trans (Real.log_le_log (walk_pos ..) ?_) (log_exp _).le
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^s)
  rw [walk_sum]
  have ht : frac (walkCap s u) ≤ (2:ℝ)^s * frac (lower w) := by
    unfold frac
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hw) scale_pos.le
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left (lower_ok w) (by positivity)))
  rw [frac,walkCap,total_eq,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_mul,binom_eq,mul_div_assoc,zero_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (upper_ok ((arg_le u s i (by rw [mem_range] at hi;omega)).trans_lt hm))) (by positivity)
  rw [arg_ok]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

end Calc

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
