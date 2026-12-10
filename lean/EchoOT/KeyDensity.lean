module

public import EchoOT.ReceiverPrefix
public import CslibFrontier.Probability.BitString.SubsetSum
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Rat.BigOperators

/-!
# Density of exceptional MR19 keys

A uniform matrix and an independent uniform key give one independent weight per row of
the packed encryption column. The leftover hash lemma bounds the mean column distance.
Markov's inequality then bounds the probability that this distance exceeds the hiding threshold.
-/

public section

namespace EchoOT.KeyDensity

open ReceiverPrefix (Setup Key Column)
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators Classical

variable {q N n : ℕ} [Fact q.Prime]

private def weights : Setup q N n × Key q N ≃ (Fin N → Column q n) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

private theorem hash_weights (A : Setup q N n) (p : Key q N) :
    Cslib.BitString.SubsetSum.hash (weights (A, p)) = ReceiverPrefix.baseColumn A p := by
  funext y
  apply Prod.ext
  · funext j
    simp only [Cslib.BitString.SubsetSum.hash, ReceiverPrefix.baseColumn, Prod.fst_sum,
      Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    cases y i <;> simp [weights, PackedRegev.bit]
  · simp only [Cslib.BitString.SubsetSum.hash, ReceiverPrefix.baseColumn, Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases y i <;> simp [weights, PackedRegev.bit]

private theorem expect_weights (f : (Fin N → Column q n) → ℝ) :
    (𝔼 A : Setup q N n, 𝔼 p : Key q N, f (weights (A, p))) = 𝔼 w, f w := by
  calc
    _ = 𝔼 ap : Setup q N n × Key q N, f (weights ap) := by
      symm
      simpa only [Finset.univ_product_univ] using
        Finset.expect_product Finset.univ Finset.univ (fun ap => f (weights ap))
    _ = _ := Fintype.expect_equiv weights _ _ (fun _ => rfl)

/-- Distinct coin vectors collide with probability exactly `1 / q^(n+1)` over the
independent uniform matrix and key. -/
theorem collision_probability (x y : PackedRegev.Bits N) (different : x ≠ y) :
    (𝔼 A : Setup q N n, 𝔼 p : Key q N,
      if ReceiverPrefix.baseColumn A p x = ReceiverPrefix.baseColumn A p y then (1 : ℝ) else 0) =
      ((q : ℝ) ^ (n + 1))⁻¹ := by
  simp_rw [← hash_weights]
  rw [expect_weights (fun w => if Cslib.BitString.SubsetSum.hash w x =
    Cslib.BitString.SubsetSum.hash w y then (1 : ℝ) else 0),
    Fintype.expect_eq_sum_div_card, Finset.sum_div]
  have h := Cslib.BitString.SubsetSum.collision_probability (G := Column q n) x y different
  simpa [ite_div, one_div, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_prod, Fintype.card_pi, ZMod.card, pow_succ] using h

/-- The rational distance used by the first-flight game agrees with finite PMF distance. -/
theorem columnDistance_eq_dist (A : Setup q N n) (p : Key q N) :
    (ReceiverPrefix.columnDistance A p : ℝ) =
    dist ((uniformOfFintype (PackedRegev.Bits N)).map (ReceiverPrefix.baseColumn A p))
      (uniformOfFintype (Column q n)) := by
  rw [dist_eq, ReceiverPrefix.columnDistance]
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_inv, Rat.cast_ofNat, uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [uniformOfFintype_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Average column distance for independent uniform `A` and `p`. -/
theorem mean_columnDistance_le :
    (𝔼 A : Setup q N n, 𝔼 p : Key q N, (ReceiverPrefix.columnDistance A p : ℝ)) ≤
      Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ N) / 2 := by
  let U := uniformOfFintype (Fin N → Column q n)
  let coins := uniformOfFintype (PackedRegev.Bits N)
  let hash := Cslib.BitString.SubsetSum.hash (ι := Fin N) (G := Column q n)
  let uniform := uniformOfFintype (Column q n)
  have h := (Cslib.BitString.SubsetSum.isTwoUniversal (ι := Fin N) (G := Column q n)).leftover_hash coins
  change dist (seededHash U coins hash) (U.bind fun w => uniform.map (w, ·)) ≤ _ at h
  have joint : seededHash U coins hash = U.bind (fun w => (coins.map (hash w)).map (w, ·)) := by
    simp only [seededHash, PMF.map_comp, Function.comp_def]
  rw [joint, dist_bind_pair] at h
  have hmean : (𝔼 w : Fin N → Column q n, dist (coins.map (hash w)) uniform) ≤
      Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ N) / 2 := by
    simp only [U, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum] at h
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    simpa [coins, Fintype.card_pi, Fintype.card_prod, ZMod.card, pow_succ, div_eq_mul_inv] using h
  rw [← expect_weights] at hmean
  simpa only [hash, hash_weights, coins, uniform, ← columnDistance_eq_dist] using hmean

/-- The probability that a uniform key fails to hide under a fixed setup. -/
@[expose] noncomputable def badDensity (A : Setup q N n) (δ : ℚ) : ℝ :=
  𝔼 p : Key q N, if ¬ ReceiverPrefix.Hiding A p δ then (1 : ℝ) else 0

private theorem threshold_mul_mean_badDensity (δ : ℚ) :
    (δ : ℝ) * (𝔼 A : Setup q N n, badDensity A δ) ≤
      𝔼 A : Setup q N n, 𝔼 p : Key q N, (ReceiverPrefix.columnDistance A p : ℝ) := by
  simp only [badDensity, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le_expect
  intro p _
  split_ifs with h
  · rw [mul_zero, columnDistance_eq_dist]
    exact dist_nonneg
  · rw [mul_one]
    change ¬ ReceiverPrefix.columnDistance A p ≤ δ at h
    exact_mod_cast (lt_of_not_ge h).le

/-- At the protocol's dimension, a uniform key is exceptional with this probability averaged
over the public matrix. -/
theorem mean_badDensity_le (security : ℕ) (hN : q ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N) :
    (𝔼 A : Setup q N n, badDensity A ((2 : ℚ) ^ security)⁻¹) ≤
      1 / (2 : ℝ) ^ (2 * security + 1) := by
  have dimension : (q : ℝ) ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N := by exact_mod_cast hN
  have extract : Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ N) ≤ ((2 : ℝ) ^ (3 * security))⁻¹ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [inv_pow, ← pow_mul, show 3 * security * 2 = 6 * security by omega, ← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using dimension)
  have markov := threshold_mul_mean_badDensity (q := q) (N := N) (n := n) ((2 : ℚ) ^ security)⁻¹
  push_cast at markov
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) security))).mp
  calc
    _ ≤ Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ N) / 2 :=
      markov.trans (mean_columnDistance_le (q := q) (N := N) (n := n))
    _ ≤ ((2 : ℝ) ^ (3 * security))⁻¹ / 2 := div_le_div_of_nonneg_right extract (by norm_num)
    _ = _ := by
      have exponents : (2 : ℝ) ^ (3 * security) * 2 = 2 ^ security * 2 ^ (2 * security + 1) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      rw [one_div, ← mul_inv, ← exponents, mul_inv, div_eq_mul_inv]

end EchoOT.KeyDensity
