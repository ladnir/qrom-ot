import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # A discrete simplex bound with the factorial prefactor -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ}

theorem simplex_card (S : Finset (I → Fin q)) (m : ℕ)
    (h : ∀ x ∈ S, ∑ i, (x i).val ≤ m) :
    S.card ≤ (m + Fintype.card I).choose (Fintype.card I) := by
  let f (x : I → Fin q) : Option I →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => i.elim (m - ∑ j, (x j).val) (fun j => (x j).val))
  have hf (x : I → Fin q) :
      ⇑(f x) = (fun i => i.elim (m - ∑ j, (x j).val) (fun j => (x j).val)) :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  have H : S.card ≤ (univ.finsuppAntidiag m : Finset (Option I →₀ ℕ)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      refine mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩
      rw [hf,Fintype.sum_option]
      exact Nat.sub_add_cancel (h x hx)
    · intro x _ y _ e
      ext i
      have E := congrFun (congrArg DFunLike.coe e) (some i)
      rw [hf,hf] at E
      exact E
  rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_option,
    show Fintype.card I + 1 + m - 1 = m + Fintype.card I by omega] at H
  have e := Nat.choose_symm (Nat.le_add_left (Fintype.card I) m)
  rw [Nat.add_sub_cancel] at e
  exact H.trans_eq e

theorem tangent_pow {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) {j : ℕ} (hj : 0 < j) :
    b^j ≤ ((j:ℝ)/t)^j * exp (t*b-j) := by
  have hj' : 0 < (j:ℝ) := by positivity
  have E : b ≤ j/t * exp (t*b/j-1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [sub_add_cancel]
    exact le_of_eq (by field_simp)
  have H := pow_le_pow_left₀ hb E j
  rw [mul_pow,← exp_natCast_mul,show (j:ℝ) * (t*b/j-1) = t*b-j by field_simp] at H
  exact H

theorem simplex (S : Finset (I → Fin q)) (b : ℝ) {t : ℝ} (ht : 0 < t)
    (hj : 0 < Fintype.card I) (hq : 0 < q)
    (h : ∀ x ∈ S, (∑ i, ((x i).val : ℝ)) + Fintype.card I ≤ b) :
    let j := Fintype.card I
    (S.card : ℝ) / (q:ℝ)^j ≤ ((j:ℝ)/(t*q))^j / j.factorial * exp (t*b-j) := by
  intro j
  rcases S.eq_empty_or_nonempty with es | ⟨x,hx⟩
  · rw [es,card_empty,Nat.cast_zero,zero_div]
    positivity
  have ha : 0 ≤ b-j := by
    have H := h x hx
    exact (sum_nonneg (fun _ _ => by positivity)).trans (le_sub_iff_add_le.mpr H)
  let m := ⌊b-j⌋₊
  have H : S.card ≤ (m+j).choose j := by
    apply simplex_card
    intro u hu
    apply Nat.le_floor
    rw [Nat.cast_sum]
    exact le_sub_iff_add_le.mpr (h u hu)
  have k : j.factorial * S.card ≤ (m+j)^j := by
    refine (Nat.mul_le_mul_left _ H).trans ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    apply Nat.descFactorial_le_pow
  have hm : (↑(m+j) : ℝ) ≤ b := by
    rw [Nat.cast_add]
    exact le_sub_iff_add_le.mp (Nat.floor_le ha)
  have hk : (j.factorial : ℝ) * S.card ≤ (↑(m+j) : ℝ)^j := by exact_mod_cast k
  have H' := (hk.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm j)).trans
    (tangent_pow ((Nat.cast_nonneg _).trans hm) ht hj)
  change _ ≤ ((j:ℝ)/t)^j * exp (t*b-j) at H'
  rw [← div_div, div_pow _ (q:ℝ)]
  have hf : (0:ℝ) < j.factorial := by positivity
  field_simp
  linarith

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
