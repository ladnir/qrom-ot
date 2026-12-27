import QromOT.Grouped.WalshLocal

/-! # Walsh mass for a group of three binary choices

The zero frequency is the density. Each other nonzero coefficient
has absolute value at least 1/8. This lets us pay for all other frequencies
from Parseval using a common rational factor. Only the nine possible
densities need checking.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 650000

def eightExponent : ℝ := 12/7

private theorem raise {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^7) : x^eightExponent ≤ y := by
  apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) hy
  rw [← Real.rpow_mul_natCast hx, show eightExponent * (↑(7 : ℕ) : ℝ) = ↑(12 : ℕ) by
    norm_num [eightExponent], Real.rpow_natCast]
  exact h

private theorem density (m : ℕ) (h : m ≤ 8) :
    ((m:ℝ)/8)^eightExponent ≤ 1 - 29/16 * (m/8 - ((m:ℝ)/8)^2) := by
  apply raise (by positivity) <;> interval_cases m <;> norm_num

private theorem other (x : ℝ) (h : x = 0 ∨ 1/8 ≤ |x|) :
    |x|^eightExponent ≤ 29/16 * x^2 := by
  rcases h with rfl|h
  · norm_num [Real.zero_rpow (by norm_num [eightExponent] : eightExponent ≠ 0)]
  apply raise (abs_nonneg _) (by positivity)
  rw [← sq_abs x, mul_pow, ← pow_mul, show 2 * 7 = 12 + 2 from rfl, pow_add]
  have e : 1 ≤ (29/16 : ℝ)^7 * |x|^2 := by
    calc
      _ ≤ (29/16 : ℝ)^7 * (1/8:ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ = |x|^12 * 1 := (mul_one _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ |x|^12)).trans_eq (by ring)

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem discrete (s : Finset (Cube I)) (hc : Fintype.card (Cube I) = 8)
    (w : Cube I) : coeff (ind s) w = 0 ∨ 1/8 ≤ |coeff (ind s) w| := by
  let z : ℤ := ∑ x ∈ s, if w ⬝ᵥ x = 0 then (1:ℤ) else -1
  have eq : coeff (ind s) w = (z:ℝ) / 8 := by
    rw [coeff_ind, hc, div_eq_inv_mul]
    simp [z,sgn]
  rw [eq]
  by_cases h : z = 0
  · left; simp [h]
  right
  have he : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr h; omega)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact div_le_div_of_nonneg_right he (by norm_num)

theorem eight_mass (s : Finset (Cube I)) (hc : Fintype.card (Cube I) = 8) :
    mass eightExponent (ind s) ≤ 1 := by
  have dc : coeff (ind s) 0 = (s.card:ℝ)/8 := by simp [coeff_ind,hc, div_eq_inv_mul]
  have e : ∑ w, coeff (ind s) w ^ 2 = (s.card:ℝ)/8 := by
    simp only [coeff, mul_pow, ← mul_sum, parseval]
    have eq : ∑ x, ind s x ^ 2 = (s.card : ℝ) := by simp [ind,ite_pow]
    rw [eq, hc]
    push_cast
    ring
  have tail := sum_le_sum (s := univ.erase 0)
    (fun w _ => other _ (discrete s hc w))
  rw [← mul_sum] at tail
  rw [← add_sum_erase _ _ (mem_univ 0),dc] at e
  rw [mass, ← add_sum_erase _ _ (mem_univ 0),dc,abs_of_nonneg (by positivity)]
  have h := density s.card ((card_le_univ s).trans_eq hc)
  linarith only [e,tail,h]

end QromOT.BatchOT.Grouped.Walsh
