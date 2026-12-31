module

public import QromOT.Concrete.Decoding.Formula
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The decoding failure bound: its numerical value at `t = 0.00468`

This file evaluates `decFormula` at `t = 468 / 100000` by rational bounds, without
`native_decide`: every transcendental value is bounded by a Taylor polynomial (`Real.exp_bound`,
`Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`) or by `Real.exp_one_gt_d9`, and every comparison
of rationals is closed by `norm_num`.

The factors, with `t = 0.00468` and `q = 65437`:

* `jsq gy t ≤ 1.033353274103`, hence `jsq gy t ^ 768 ≤ 8.771899293438e10` (`2^36.352`), by a cube
  and eight squarings, each rounded up to thirteen significant digits;
* `jsq (gM 360) t ≤ 1.064119463941`, hence `jsq (gM 360) t ^ 512 ≤ 6.592925121483e13`
  (`2^45.906`), by a square and eight squarings;
* `exp (-(t q / 2)) · gM 8 t ^ 2 ≤ 9.100760865356e-54` (`2^-176.198`): `sinh u ≤ eᵘ / 2` merges the
  large factor `e^{2u}`, `u = t q / 16`, of `gM 8 t ^ 2` with `exp (-(t q / 2))` into
  `exp (-(t (3 q - 1) / 8)) = exp (-114.84135)`, bounded through `e ≥ 2.7182818283`;
* `4 · 169 · C(281, 2) = 26593840` (`2^24.665`).

The product is `2^-69.2754`.

## Main results

* `decFormula_le_69`: `decFormula (468 / 100000) ≤ 2⁻⁶⁹`.
* `decFormula_le`: `decFormula (468 / 100000) ≤ 2⁻⁶⁸`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset
open QromOT.BatchOT.Ring512 (q)

/-! ### Generic bounds -/

/-- The odd Taylor polynomial of `sinh` of degree `9`, plus the remainder bound of
`Real.exp_bound` at order `11`: an upper bound for `sinh y` on `[0, 1]`. -/
private def sinhUB (y : ℝ) : ℝ :=
  y + y ^ 3 / 6 + y ^ 5 / 120 + y ^ 7 / 5040 + y ^ 9 / 362880 + y ^ 11 * (12 / 439084800)

/-- `sinh y ≤ sinhUB y` for `0 ≤ y ≤ 1`, from the Taylor bounds of `exp y` and `exp (-y)`. -/
private theorem sinh_le_sinhUB {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.sinh y ≤ sinhUB y := by
  have ha := Real.exp_bound' h0 h1 (n := 11) (by norm_num)
  have hy : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have hb := (abs_le.1 (Real.exp_bound hy (n := 11) (by norm_num))).1
  rw [abs_neg, abs_of_nonneg h0] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ha hb
  rw [Real.sinh_eq, sinhUB]
  norm_num at ha hb ⊢
  linarith

/-- An upper bound for `exp x` on `[0, 1]`: the Taylor polynomial of degree `3` plus the
remainder bound of `Real.exp_bound'` at order `4`. -/
private theorem exp_le_of {x B : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) ≤ B) : Real.exp x ≤ B := by
  have := Real.exp_bound' h0 h1 (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- `cm m x ≥ 0` for `x ≥ 0`. -/
private theorem cm_nonneg_of_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cm m x := by
  unfold cm
  split_ifs
  · exact zero_le_one
  · have h := Real.sinh_nonneg_iff.2 (by positivity : 0 ≤ (m : ℝ) * x / 2)
    positivity

/-- `cm m x = sinh y / y` with `y = m x / 2` is at most `sinhUB y / y` when `0 < y ≤ 1`; any `B`
above that bounds `cm m x`. -/
private theorem cm_le_of {m : ℕ} {x B : ℝ} (h0 : 0 < (m : ℝ) * x / 2) (h1 : (m : ℝ) * x / 2 ≤ 1)
    (h : sinhUB ((m : ℝ) * x / 2) / ((m : ℝ) * x / 2) ≤ B) : cm m x ≤ B := by
  have hx : x ≠ 0 := by rintro rfl; simp at h0
  rw [cm, ite_eq_right hx]
  refine le_trans (le_of_eq ?_) (le_trans (div_le_div_of_nonneg_right
    (sinh_le_sinhUB h0.le h1) h0.le) h)
  field_simp

/-- For a large argument: `cm m x ≤ exp (m x / 2) / (m x)`, since `2 sinh y ≤ eʸ`. -/
private theorem cm_le_exp {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    cm m x ≤ Real.exp ((m : ℝ) * x / 2) / ((m : ℝ) * x) := by
  rw [cm, ite_eq_right hx.ne']
  have : 0 < (m : ℝ) * x := by positivity
  gcongr
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (-((m : ℝ) * x / 2))]

/-- `gM M t ≥ 0` for `t ≥ 0`. -/
private theorem gM_nonneg (M : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gM M t := by
  unfold gM
  have := cm_nonneg_of_nonneg q (x := t / M) (by positivity)
  have := cm_nonneg_of_nonneg M (x := t / M) (by positivity)
  positivity

/-- `jsq g t ≥ 0`. -/
private theorem jsq_nonneg (g : ℝ → ℝ) (t : ℝ) : 0 ≤ jsq g t := by
  unfold jsq; positivity

/-- `jsq g t` is monotone in nonnegative values `g t`, `g (2t)`. -/
private theorem jsq_le {g : ℝ → ℝ} {t a b : ℝ} (h1 : 0 ≤ g t) (h2 : g t ≤ a) (h3 : 0 ≤ g (2 * t))
    (h4 : g (2 * t) ≤ b) : jsq g t ≤ (3 + 4 * a ^ 2 + b ^ 2) / 8 := by
  have := pow_le_pow_left₀ h1 h2 2
  have := pow_le_pow_left₀ h3 h4 2
  unfold jsq
  linarith

/-- A product of three nonnegative factors is monotone in each. -/
private theorem mul3_le {a b c A B C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha : a ≤ A)
    (hb : b ≤ B) (hc : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul ha hb hb0 (ha0.trans ha)) hc hc0
    (mul_nonneg (ha0.trans ha) (hb0.trans hb))

/-- One squaring step of a power chain: `x² ≤ a` gives `x^(2n) ≤ aⁿ`. -/
private theorem pow_sq_le {x a : ℝ} (n : ℕ) (h : x ^ 2 ≤ a) : x ^ (2 * n) ≤ a ^ n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h n

/-- `exp (-A) (eᵃ (eᵇ / c) d)² = exp (2a + 2b - A) (d / c)²`. -/
private theorem exp_sq_identity (A a b c d : ℝ) :
    Real.exp (-A) * (Real.exp a * (Real.exp b / c) * d) ^ 2 =
      Real.exp (2 * a + 2 * b - A) * (d / c) ^ 2 := by
  rw [show 2 * a + 2 * b - A = a + a + (b + b) + -A by ring]
  simp only [Real.exp_add]
  ring

/-! ### The factor `jsq gy t ^ 768` -/

/-- `gy 0.00468 = sinh(0.31122) / 0.31122 ≈ 1.0162213406885`. -/
theorem gy_t_le : gy (468 / 100000) ≤ 1.016221340689 :=
  cm_le_of (by norm_num) (by norm_num) (by norm_num [sinhUB])

/-- `gy 0.00936 = sinh(0.62244) / 0.62244 ≈ 1.0658343866354`. -/
theorem gy_2t_le : gy (2 * (468 / 100000)) ≤ 1.065834386636 :=
  cm_le_of (by norm_num) (by norm_num) (by norm_num [sinhUB])

/-- `jsq gy 0.00468 ≈ 1.0333532741028`. -/
theorem jsq_gy_le : jsq gy (468 / 100000) ≤ 1.033353274103 :=
  (jsq_le (cm_nonneg_of_nonneg _ (by norm_num)) gy_t_le (cm_nonneg_of_nonneg _ (by norm_num))
    gy_2t_le).trans (by norm_num)

/-- `jsq gy 0.00468 ^ 768 ≈ 8.7718992934e10 = 2^36.352`. -/
theorem jsq_gy_pow_le : jsq gy (468 / 100000) ^ 768 ≤ 8.771899293438e10 := by
  calc jsq gy (468 / 100000) ^ 768
      ≤ (1.033353274103 : ℝ) ^ 768 := pow_le_pow_left₀ (jsq_nonneg _ _) jsq_gy_le 768
    _ = ((1.033353274103 : ℝ) ^ 3) ^ 256 := pow_mul _ 3 256
    _ ≤ (1.103434248536 : ℝ) ^ 256 := pow_le_pow_left₀ (by norm_num) (by norm_num) 256
    _ ≤ (1.217567140843 : ℝ) ^ 128 := pow_sq_le 128 (by norm_num)
    _ ≤ (1.482469742461 : ℝ) ^ 64 := pow_sq_le 64 (by norm_num)
    _ ≤ (2.197716537313 : ℝ) ^ 32 := pow_sq_le 32 (by norm_num)
    _ ≤ (4.82995797838 : ℝ) ^ 16 := pow_sq_le 16 (by norm_num)
    _ ≤ (2.332849407292e1 : ℝ) ^ 8 := pow_sq_le 8 (by norm_num)
    _ ≤ (5.442186357103e2 : ℝ) ^ 4 := pow_sq_le 4 (by norm_num)
    _ ≤ (2.961739234544e5 : ℝ) ^ 2 := pow_sq_le 2 (by norm_num)
    _ ≤ (8.771899293438e10 : ℝ) ^ 1 := pow_sq_le 1 (by norm_num)
    _ = 8.771899293438e10 := pow_one _

/-! ### The factor `jsq (gM 360) t ^ 512` -/

/-- `gM 360 0.00468 = exp(t/720) · sinh(0.42534)/0.42534 · sinh(t/2)/(t/2) ≈ 1.0304339900792`. -/
theorem gM360_t_le : gM 360 (468 / 100000) ≤ 1.03043399008 := by
  unfold gM
  refine le_trans (mul3_le (A := 1.000006500022) (B := 1.030426351911) (C := 1.000000912601)
    (Real.exp_pos _).le (cm_nonneg_of_nonneg _ (by norm_num))
    (cm_nonneg_of_nonneg _ (by norm_num))
    (exp_le_of (by norm_num) (by norm_num) (by norm_num))
    (cm_le_of (by norm_num [q]) (by norm_num [q]) (by norm_num [sinhUB, q]))
    (cm_le_of (by norm_num) (by norm_num) (by norm_num [sinhUB]))) (by norm_num)

/-- `gM 360 0.00936 = exp(2t/720) · sinh(0.85068)/0.85068 · sinh(t)/t ≈ 1.1250683889773`. -/
theorem gM360_2t_le : gM 360 (2 * (468 / 100000)) ≤ 1.125068388978 := by
  unfold gM
  refine le_trans (mul3_le (A := 1.000013000085) (B := 1.125049656297) (C := 1.000003650404)
    (Real.exp_pos _).le (cm_nonneg_of_nonneg _ (by norm_num))
    (cm_nonneg_of_nonneg _ (by norm_num))
    (exp_le_of (by norm_num) (by norm_num) (by norm_num))
    (cm_le_of (by norm_num [q]) (by norm_num [q]) (by norm_num [sinhUB, q]))
    (cm_le_of (by norm_num) (by norm_num) (by norm_num [sinhUB]))) (by norm_num)

/-- `jsq (gM 360) 0.00468 ≈ 1.0641194639408`. -/
theorem jsq_gM360_le : jsq (gM 360) (468 / 100000) ≤ 1.064119463941 :=
  (jsq_le (gM_nonneg _ (by norm_num)) gM360_t_le (gM_nonneg _ (by norm_num)) gM360_2t_le).trans
    (by norm_num)

/-- `jsq (gM 360) 0.00468 ^ 512 ≈ 6.5929251215e13 = 2^45.906`. -/
theorem jsq_gM360_pow_le : jsq (gM 360) (468 / 100000) ^ 512 ≤ 6.592925121483e13 := by
  calc jsq (gM 360) (468 / 100000) ^ 512
      ≤ (1.064119463941 : ℝ) ^ 512 := pow_le_pow_left₀ (jsq_nonneg _ _) jsq_gM360_le 512
    _ = ((1.064119463941 : ℝ) ^ 2) ^ 256 := pow_mul _ 2 256
    _ ≤ (1.132350233539 : ℝ) ^ 256 := pow_le_pow_left₀ (by norm_num) (by norm_num) 256
    _ ≤ (1.282217051396 : ℝ) ^ 128 := pow_sq_le 128 (by norm_num)
    _ ≤ (1.644080566891 : ℝ) ^ 64 := pow_sq_le 64 (by norm_num)
    _ ≤ (2.703000910429 : ℝ) ^ 32 := pow_sq_le 32 (by norm_num)
    _ ≤ (7.306213921781 : ℝ) ^ 16 := pow_sq_le 16 (by norm_num)
    _ ≤ (5.338076187083e1 : ℝ) ^ 8 := pow_sq_le 8 (by norm_num)
    _ ≤ (2.849505737911e3 : ℝ) ^ 4 := pow_sq_le 4 (by norm_num)
    _ ≤ (8.119682950388e6 : ℝ) ^ 2 := pow_sq_le 2 (by norm_num)
    _ ≤ (6.592925121483e13 : ℝ) ^ 1 := pow_sq_le 1 (by norm_num)
    _ = 6.592925121483e13 := pow_one _

/-! ### The Chernoff factor and the rounding tail `gM 8 t ^ 2` -/

/-- `exp (2296827 / 20000) = exp 114.84135 ≥ 7.498330806366e49`, from `e ≥ 2.7182818283` and the
Taylor sum of `exp 0.84135` to degree `13`. -/
theorem exp_v_ge : (7.498330806366e49 : ℝ) ≤ Real.exp (2296827 / 20000) := by
  have h1 : (2.7182818283 : ℝ) ^ 114 ≤ Real.exp 1 ^ 114 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 114
  have h2 := Real.sum_le_exp_of_nonneg (x := 16827 / 20000) (by norm_num) 14
  have h3 : Real.exp (2296827 / 20000) = Real.exp 1 ^ 114 * Real.exp (16827 / 20000) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  rw [h3]
  calc (7.498330806366e49 : ℝ)
      ≤ 2.7182818283 ^ 114 * ∑ i ∈ range 14, (16827 / 20000 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ Real.exp 1 ^ 114 * Real.exp (16827 / 20000) :=
        mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => by positivity) (by positivity)

/-- `gM 8 0.00468 ≤ exp (t/16) · exp (u) / (2u) · 1.000000912601` with `u = q t / 16 ≈ 19.14`:
the factor `cm q (t/8)` is bounded by `cm_le_exp`, the factor `cm 8 (t/8)` by Taylor. -/
theorem gM8_le : gM 8 (468 / 100000) ≤
    Real.exp ((468 / 100000 : ℝ) / (2 * ((8 : ℕ) : ℝ))) *
      (Real.exp ((q : ℝ) * ((468 / 100000 : ℝ) / ((8 : ℕ) : ℝ)) / 2) /
        ((q : ℝ) * ((468 / 100000 : ℝ) / ((8 : ℕ) : ℝ)))) * 1.000000912601 := by
  unfold gM
  exact mul3_le (Real.exp_pos _).le (cm_nonneg_of_nonneg _ (by norm_num))
    (cm_nonneg_of_nonneg _ (by norm_num)) le_rfl
    (cm_le_exp (by norm_num [q]) (by norm_num))
    (cm_le_of (by norm_num) (by norm_num) (by norm_num [sinhUB]))

/-- `exp (-(t q / 2)) · gM 8 t ^ 2 ≈ 9.1007608654e-54 = 2^-176.198` at `t = 0.00468`: the large
factor `e^{2u}` of `gM 8 t ^ 2` cancels against `exp (-(t q / 2))`, leaving `exp (-114.84135)`. -/
theorem tail_le :
    Real.exp (-((468 / 100000 : ℝ) * q / 2)) * gM 8 (468 / 100000) ^ 2 ≤ 9.100760865356e-54 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gM_nonneg 8 (by norm_num)) gM8_le 2)
    (Real.exp_pos (-((468 / 100000 : ℝ) * q / 2))).le
  rw [exp_sq_identity] at h
  refine h.trans ?_
  have hE : ∀ z : ℝ, z = -(2296827 / 20000) → Real.exp z ≤ (7.498330806366e49 : ℝ)⁻¹ := by
    rintro z rfl
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) exp_v_ge
  calc _ ≤ (7.498330806366e49 : ℝ)⁻¹ *
        (1.000000912601 / ((q : ℝ) * ((468 / 100000 : ℝ) / ((8 : ℕ) : ℝ)))) ^ 2 :=
        mul_le_mul_of_nonneg_right (hE _ (by norm_num [q])) (sq_nonneg _)
    _ ≤ 9.100760865356e-54 := by norm_num [q]

/-! ### The whole formula -/

/-- `decFormula t`, regrouped by factor, with `4 · 169 · C(281, 2) = 26593840`. -/
theorem decFormula_eq : decFormula (468 / 100000) =
    26593840 * jsq gy (468 / 100000) ^ 768 * jsq (gM 360) (468 / 100000) ^ 512 *
      (Real.exp (-((468 / 100000 : ℝ) * q / 2)) * gM 8 (468 / 100000) ^ 2) := by
  have hc : Nat.choose 281 2 = 39340 := by rw [Nat.choose_two_right]
  unfold decFormula pairMgf
  rw [hc]
  push_cast
  ring

/-- **The decoding failure bound at `t = 0.00468` is below `2⁻⁶⁹`** (its value is `2^-69.2754`). -/
theorem decFormula_le_69 : decFormula (468 / 100000) ≤ 2 ^ (-69 : ℤ) := by
  rw [decFormula_eq]
  calc _ ≤ 26593840 * 8.771899293438e10 * 6.592925121483e13 * 9.100760865356e-54 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left jsq_gy_pow_le (by norm_num))
          jsq_gM360_pow_le (pow_nonneg (jsq_nonneg _ _) _) (by norm_num)) tail_le
          (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by norm_num)
    _ ≤ 2 ^ (-69 : ℤ) := by norm_num

/-- **The decoding failure bound at `t = 0.00468` is below `2⁻⁶⁸`.** -/
theorem decFormula_le : decFormula (468 / 100000) ≤ 2 ^ (-68 : ℤ) :=
  decFormula_le_69.trans (by norm_num)

end QromOT.BatchOT.DecBound
