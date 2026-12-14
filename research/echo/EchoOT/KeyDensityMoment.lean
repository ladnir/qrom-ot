module

public import EchoOT.KeyDensity
import all EchoOT.KeyDensity

/-!
# A second-moment bound on exceptional MR19 keys

The pointwise squared distance of a hashed column from uniform is bounded by its
excess collision probability. Average this inequality over the independent matrix
and key before applying Markov at the squared hiding threshold.
-/

public section

namespace EchoOT.KeyDensity

open ReceiverPrefix (Setup Key Column)
open Cslib.Probability Cslib.Probability.PMF
open Finset
open scoped BigOperators Classical

variable {q N n : ℕ} [Fact q.Prime]

/-- Four times the mean squared distance is at most output size divided by the
number of possible binary coin vectors. The squared distance is taken before
averaging over the public matrix and the key. -/
theorem four_mul_mean_columnDistance_sq_le :
    4 * (𝔼 A : Setup q N n, 𝔼 p : Key q N, (ReceiverPrefix.columnDistance A p : ℝ) ^ 2) ≤
      (q : ℝ) ^ (n + 1) / 2 ^ N := by
  let hash := Cslib.BitString.SubsetSum.hash (ι := Fin N) (G := Column q n)
  let U := uniformOfFintype (Fin N → Column q n)
  let coins := uniformOfFintype (PackedRegev.Bits N)
  let output := uniformOfFintype (Column q n)
  let size := (Fintype.card (Column q n) : ℝ)
  let collision w := collisionProbability (coins.map (hash w))
  have size_pos : 0 < size := Nat.cast_pos.mpr Fintype.card_pos
  have meanCollision : (𝔼 w, collision w) ≤ ((2 : ℝ) ^ N)⁻¹ + size⁻¹ := by
    have native := IsTwoUniversal.collisionProbability_le
      (Cslib.BitString.SubsetSum.isTwoUniversal (ι := Fin N) (G := Column q n)) coins
    change (∑ w, (U w).toReal * collision w) ≤ collisionProbability coins + size⁻¹ at native
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
    simpa [U, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      coins, Fintype.card_pi] using native
  have uniformBound (w : Fin N → Column q n) :
      4 * dist (coins.map (hash w)) output ^ 2 ≤ size * collision w - 1 :=
    dist_uniform_sq_le _
  have meanDist :
      4 * (𝔼 w, dist (coins.map (hash w)) output ^ 2) ≤ size * (𝔼 w, collision w) - 1 := by
    have point := expect_le_expect (s := (univ : Finset (Fin N → Column q n)))
      (fun w _ => uniformBound w)
    simpa only [expect_sub_distrib, ← mul_expect, Fintype.expect_const] using point
  have reindex :
      (𝔼 A : Setup q N n, 𝔼 p : Key q N, (ReceiverPrefix.columnDistance A p : ℝ) ^ 2) =
        𝔼 w, dist (coins.map (hash w)) output ^ 2 := by
    rw [← expect_weights]
    simp only [hash, hash_weights, coins, output, ← columnDistance_eq_dist]
  rw [reindex]
  calc
    _ ≤ size * (𝔼 w, collision w) - 1 := meanDist
    _ ≤ size * (((2 : ℝ) ^ N)⁻¹ + size⁻¹) - 1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left meanCollision size_pos.le) 1
    _ = _ := by
      rw [mul_add, mul_inv_cancel₀ size_pos.ne', add_sub_cancel_right, ← div_eq_mul_inv]
      simp [size, Fintype.card_prod, Fintype.card_pi, ZMod.card, pow_succ]

private theorem threshold_sq_mul_mean_badDensity (δ : ℚ) (nonneg : 0 ≤ δ) :
    (δ : ℝ) ^ 2 * (𝔼 A : Setup q N n, badDensity A δ) ≤
      𝔼 A : Setup q N n, 𝔼 p : Key q N, (ReceiverPrefix.columnDistance A p : ℝ) ^ 2 := by
  simp only [badDensity, mul_expect]
  apply expect_le_expect
  intro A _
  apply expect_le_expect
  intro p _
  split_ifs with exceptional
  · rw [mul_zero]
    exact sq_nonneg _
  · rw [mul_one]
    apply pow_le_pow_left₀
    · exact_mod_cast nonneg
    · change ¬ ReceiverPrefix.columnDistance A p ≤ δ at exceptional
      exact_mod_cast (lt_of_not_ge exceptional).le

/-- At the same dimension and hiding threshold, the second moment yields the
exceptional-key density `2^{-(4 security + 2)}`. -/
theorem mean_badDensity_le_sq (security : ℕ) (hN : q ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N) :
    (𝔼 A : Setup q N n, badDensity A ((2 : ℚ) ^ security)⁻¹) ≤
      1 / (2 : ℝ) ^ (4 * security + 2) := by
  let density := 𝔼 A : Setup q N n, badDensity A ((2 : ℚ) ^ security)⁻¹
  have dimension : (q : ℝ) ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N := by exact_mod_cast hN
  have small : (q : ℝ) ^ (n + 1) / 2 ^ N ≤ ((2 : ℝ) ^ (6 * security))⁻¹ := by
    rw [← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using dimension)
  have markov := threshold_sq_mul_mean_badDensity (q := q) (N := N) (n := n)
    ((2 : ℚ) ^ security)⁻¹ (by positivity)
  push_cast at markov
  let factor := 4 * (((2 : ℝ) ^ security)⁻¹) ^ 2
  have factor_pos : 0 < factor := by dsimp [factor]; positivity
  change density ≤ _
  apply (mul_le_mul_iff_right₀ factor_pos).mp
  calc
    factor * density = 4 * ((((2 : ℝ) ^ security)⁻¹) ^ 2 * density) := by
      dsimp only [factor]
      ring
    _ ≤ 4 * (𝔼 A : Setup q N n, 𝔼 p : Key q N, (ReceiverPrefix.columnDistance A p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left markov (by norm_num)
    _ ≤ ((2 : ℝ) ^ (6 * security))⁻¹ :=
      (four_mul_mean_columnDistance_sq_le (q := q) (N := N) (n := n)).trans small
    _ = factor * (1 / (2 : ℝ) ^ (4 * security + 2)) := by
      dsimp only [factor]
      rw [one_div, inv_pow, ← pow_mul]
      calc
        _ = 4 * ((2 : ℝ) ^ (6 * security + 2))⁻¹ := by
          rw [pow_add, mul_inv, show (2 : ℝ) ^ 2 = 4 by norm_num]
          ring
        _ = _ := by
          rw [show 6 * security + 2 = (4 * security + 2) + security * 2 by omega, pow_add, mul_inv]
          ring

end EchoOT.KeyDensity
