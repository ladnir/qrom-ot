import QromOT.Security.General.Realization
import CslibFrontier.Crypto.Negligible.Dyadic

/-! # Asymptotic loss of the four-round local OT -/

noncomputable section

namespace QromOT.BatchOT.General.Realization

open Cslib Cslib.Crypto QromOT.BatchOTq
open scoped NNReal

/-- The entropy margins and statistical assumptions needed by the passive and receiver bounds.
The decoding bound is the batch decoding error and the hiding bound is for one row. -/
structure AsymptoticLoss (P : ℕ → Params) (S : ∀ n, (P n).Sound)
    (H : ∀ n, Receiver.Rows.RowHiding (P n)) : Prop where
  rows : PolynomiallyBounded (fun n => Fintype.card (P n).Row)
  salt : ∀ n, 2 ^ n ≤ Fintype.card (P n).Salt
  outSalt : ∀ n, 2 ^ n ≤ Fintype.card (P n).OutSalt
  odd : ∀ n, 2 ^ n ≤ Fintype.card {Δ : (P n).L // (P n).π Δ = 1}
  pad : ∀ n, 2 ^ n ≤ Fintype.card (P n).Pad
  hidingError : Negligible (fun n => (H n).τ.toNNReal)
  decoding : Negligible (fun n => (S n).decFail.toNNReal)

namespace AsymptoticLoss

variable {P : ℕ → Params} {S : ∀ n, (P n).Sound}
  {H : ∀ n, Receiver.Rows.RowHiding (P n)}

/-- A positive public cutoff that keeps the clipped hiding term linear in the hiding error. -/
def cutoff (H : ∀ n, Receiver.Rows.RowHiding (P n)) (n : ℕ) : ℝ :=
  (H n).τ + 1 / (2 : ℝ) ^ n

theorem cutoff_pos (H : ∀ n, Receiver.Rows.RowHiding (P n)) (n : ℕ) : 0 < cutoff H n :=
  add_pos_of_nonneg_of_pos (H n).τ_nonneg (by positivity)

theorem div_two_pow_negligible {X : ℕ → ℕ} (hX : PolynomiallyBounded X) :
    Negligible (fun n => ((X n : ℝ) / (2 : ℝ) ^ n).toNNReal) := by
  apply negligible_of_le (PolynomiallyBounded.negligible_div_two_pow hX)
  intro n
  apply Real.toNNReal_le_iff_le_coe.mpr
  simp

theorem rank_negligible :
    Negligible (fun n : ℕ => (1 / (2 : ℝ) ^ n).toNNReal) := by
  simpa using div_two_pow_negligible (PolynomiallyBounded.const 1)

theorem fs_negligible {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Negligible (fun n => (((2 * (q n : ℝ) + 1) ^ 2 + 2) / (2 : ℝ) ^ n).toNNReal) := by
  have hp : PolynomiallyBounded (fun n => (2 * q n + 1) ^ 2 + 2) := by fun_prop
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    div_two_pow_negligible hp

private theorem cutoff_negligible (loss : AsymptoticLoss P S H) :
    Negligible (fun n => (cutoff H n).toNNReal) := by
  have h := loss.hidingError.add_fun rank_negligible
  exact negligible_of_le h fun n => Real.toNNReal_add_le

private theorem inv_card_negligible {D : ℕ → ℕ} (hD : ∀ n, 2 ^ n ≤ D n) :
    Negligible (fun n => ((D n : ℝ≥0)⁻¹)) := by
  apply negligible_of_le negligible_inv_two_pow
  intro n
  have hn : (2 : ℝ≥0) ^ n ≤ D n := by exact_mod_cast hD n
  exact inv_anti₀ (by positivity) hn

private theorem coe_sqrt_inv_card {D : ℕ} :
    ((NNReal.sqrt ((D : ℝ≥0)⁻¹) : ℝ≥0) : ℝ) = 1 / √(D : ℝ) := by
  rw [Real.coe_sqrt, NNReal.coe_inv, NNReal.coe_natCast, Real.sqrt_inv, one_div]

private theorem paperL_nonneg (n : ℕ) : 0 ≤ Receiver.Freshness.paperL n := by
  by_cases hn : n = 0
  · simp [Receiver.Freshness.paperL, hn]
  · rw [Receiver.Freshness.paperL, ite_eq_right hn]
    have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    apply mul_nonneg (by linarith)
    exact add_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr h))

private theorem paperL_le (n : ℕ) :
    Receiver.Freshness.paperL n ≤ ((4 * (n + 1) * (1 + n ^ 2) : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · norm_num [Receiver.Freshness.paperL, hn]
  · rw [Receiver.Freshness.paperL, ite_eq_right hn]
    push_cast
    apply mul_le_mul
    · linarith
    · nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact add_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr h))
    · positivity

private theorem paperL_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBoundedNNReal (fun n => (Receiver.Freshness.paperL (q n)).toNNReal) := by
  refine ⟨fun n => 4 * (q n + 1) * (1 + (q n) ^ 2), by fun_prop, fun n => ?_⟩
  exact Real.toNNReal_le_iff_le_coe.mpr (paperL_le (q n))

theorem passive_negligible (loss : AsymptoticLoss P S H)
    {qm qb : ℕ → ℕ} (hqm : PolynomiallyBounded qm) :
    Negligible (fun n => (Passive.εP (P n) (S n) (H n) (qm n) (qb n)).toNNReal) := by
  let D := fun n => Fintype.card {Δ : (P n).L // (P n).π Δ = 1}
  have hs := (inv_card_negligible (D := D) loss.odd).sqrt
  have h := loss.decoding.add_fun
    (((loss.hidingError.const_mul 2).polynomiallyBounded_mul loss.rows).add_fun
      ((hs.polynomiallyBounded_mul hqm).const_mul 2))
  refine negligible_of_le h fun n => Real.toNNReal_le_iff_le_coe.mpr ?_
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    coe_sqrt_inv_card, Real.coe_toNNReal _ (H n).τ_nonneg]
  unfold Passive.εP
  change _ ≤ max (S n).decFail 0 + _
  dsimp only [D]
  rw [div_eq_mul_one_div]
  linarith only [le_max_left (S n).decFail 0]

private theorem clipped_term_le (H : ∀ n, Receiver.Rows.RowHiding (P n)) (n : ℕ) (q : ℕ) :
    (√((H n).τ ^ 2 / (4 * cutoff H n)) + √((q : ℝ) / Fintype.card (P n).Pad)) ^ 2 ≤
      (H n).τ + 2 * ((q : ℝ) / Fintype.card (P n).Pad) := by
  let a := (H n).τ ^ 2 / (4 * cutoff H n)
  let b := (q : ℝ) / Fintype.card (P n).Pad
  have hc := cutoff_pos H n
  have hτ := (H n).τ_nonneg
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) (by positivity)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hτc : (H n).τ ≤ cutoff H n := le_add_of_nonneg_right (by positivity)
  have hac : a ≤ (H n).τ / 4 := by
    apply (div_le_iff₀ (show 0 < 4 * cutoff H n by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hτc hτ]
  change (√a + √b) ^ 2 ≤ _
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b), hac, hτ]

theorem receiver_negligible (loss : AsymptoticLoss P S H)
    {qm qb : ℕ → ℕ} (hqm : PolynomiallyBounded qm) (hqb : PolynomiallyBounded qb) :
    Negligible (fun n =>
      (Receiver.Case.clippedReceiverBound (H n) (cutoff H n) (qm n) (qb n)).toNNReal) := by
  let Ds := fun n => Fintype.card (P n).Salt
  let Do := fun n => Fintype.card (P n).OutSalt
  let Dl := fun n => Fintype.card {Δ : (P n).L // (P n).π Δ = 1}
  let Dp := fun n => Fintype.card (P n).Pad
  have hs := (((inv_card_negligible (D := Ds) loss.salt).sqrt).polynomiallyBounded_mul hqb).const_mul 4
  have ho := (((inv_card_negligible (D := Do) loss.outSalt).sqrt).polynomiallyBounded_mul hqm).const_mul 4
  have hl := (((inv_card_negligible (D := Dl) loss.odd).sqrt).polynomiallyBounded_mul hqm).const_mul 2
  have hp := ((inv_card_negligible (D := Dp) loss.pad).polynomiallyBounded_mul hqm).const_mul 2
  have hr := (((cutoff_negligible loss).add_fun
    ((loss.hidingError.add_fun hp).polynomiallyBoundedNNReal_mul (paperL_poly hqm))).const_mul
      2).polynomiallyBounded_mul loss.rows
  refine negligible_of_le (((hs.add_fun hr).add_fun ho).add_fun hl) fun n =>
    Real.toNNReal_le_iff_le_coe.mpr ?_
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    coe_sqrt_inv_card, NNReal.coe_inv, Real.coe_toNNReal _ (H n).τ_nonneg,
    Real.coe_toNNReal _ (cutoff_pos H n).le, Real.coe_toNNReal _ (paperL_nonneg _)]
  unfold Receiver.Case.clippedReceiverBound
  dsimp only [Ds, Do, Dl, Dp, Receiver.HiddenSpike.OddL]
  rw [div_eq_mul_one_div (4 * (qb n : ℝ)), div_eq_mul_one_div (4 * (qm n : ℝ)),
    div_eq_mul_one_div (2 * (qm n : ℝ))]
  have hb := mul_le_mul_of_nonneg_left (clipped_term_le H n (qm n)) (paperL_nonneg (qm n))
  have hr := mul_le_mul_of_nonneg_left (add_le_add_left hb (cutoff H n))
    (show 0 ≤ (Fintype.card (P n).Row : ℝ) * 2 by positivity)
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

end AsymptoticLoss
end QromOT.BatchOT.General.Realization
