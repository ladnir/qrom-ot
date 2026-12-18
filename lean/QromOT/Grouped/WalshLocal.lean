import QromOT.Grouped.Walsh

/-! # Walsh mass of a four-way group -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


def exponent : ℝ := 20/13

theorem exponent_lo : 1 ≤ exponent := by norm_num [exponent]
theorem exponent_hi : exponent ≤ 2 := by norm_num [exponent]

private theorem power_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^20 ≤ y^13) : x^exponent ≤ y := by
  apply le_of_pow_le_pow_left₀ (by decide : 13 ≠ 0) hy
  rw [← Real.rpow_mul_natCast hx, show exponent * (↑(13 : ℕ) : ℝ) = ↑(20 : ℕ) by
    norm_num [exponent], Real.rpow_natCast]
  exact h

variable {I : Type*} [Fintype I] [DecidableEq I]

def ind (s : Finset (Cube I)) (x : Cube I) : ℝ := if x ∈ s then 1 else 0

theorem coeff_ind (s : Finset (Cube I)) (w : Cube I) :
    coeff (ind s) w = (Fintype.card (Cube I) : ℝ)⁻¹ * ∑ x ∈ s, sgn (w ⬝ᵥ x) := by
  simp [coeff,ind,ite_mul]

theorem sum_sign (w : Cube I) :
    ∑ x, sgn (w ⬝ᵥ x) = if w = 0 then (Fintype.card (Cube I) : ℝ) else 0 := by
  simpa [dotProduct_comm w] using orth w 0

private theorem small (s : Finset (Cube I)) (hc : Fintype.card (Cube I) = 4)
    (hs : s.card ≤ 2) : mass exponent (ind s) ≤ 1 := by
  have h : ∀ w, |coeff (ind s) w| ^ exponent ≤
      (if s.card = 2 then 2 else 4) * coeff (ind s) w ^ 2 := by
    intro w
    rw [coeff_ind, hc]
    interval_cases he : s.card
    · rw [card_eq_zero.mp he]
      norm_num [Real.zero_rpow (show exponent ≠ 0 by norm_num [exponent])]
    · obtain ⟨x,rfl⟩ := card_eq_one.mp he
      simp only [sum_singleton,abs_mul,abs_sgn,mul_one]
      rw [← sq_abs ( _ * _),abs_mul,abs_sgn,mul_one]
      norm_num
      apply power_le <;> norm_num
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
      rw [sum_pair hxy]
      have e : ∀ a, sgn a = 1 ∨ sgn a = -1 := by intro a; unfold sgn; split <;> simp
      rcases e (w ⬝ᵥ x) with h₁|h₁ <;> rcases e (w ⬝ᵥ y) with h₂|h₂ <;>
        rw [h₁,h₂] <;> norm_num [Real.zero_rpow (show exponent ≠ 0 by norm_num [exponent])] <;>
        apply power_le <;> norm_num
  refine (sum_le_sum (s := univ) (fun w _ => h w)).trans ?_
  rw [← mul_sum]
  simp only [coeff, mul_pow, ← mul_sum, parseval]
  have eq : ∑ x, ind s x ^ 2 = (s.card : ℝ) := by
    simp [ind,ite_pow]
  rw [eq,hc]
  interval_cases he : s.card <;> norm_num

/-- A three-point subset is the complement of a singleton. Its absolute
spectrum consists of one 3/4 and three 1/4 coefficients. -/
theorem local_mass (s : Finset (Cube I)) (hc : Fintype.card (Cube I) = 4) :
    mass exponent (ind s) ≤ 1 := by
  by_cases h : s.card ≤ 2
  · exact small s hc h
  have hn := card_le_univ s
  rw [hc] at hn
  by_cases h3 : s.card = 3
  · have ht : (univ \ s).card = 1 := by rw [card_sdiff_of_subset (subset_univ s),card_univ,hc,h3]
    obtain ⟨x,hx⟩ := card_eq_one.mp ht
    have hb (w : Cube I) : |coeff (ind s) w| ^ exponent ≤
        if w = 0 then 643/1000 else 119/1000 := by
      rw [coeff_ind]
      split
      next hw => subst w; simp [h3,hc]; apply power_le <;> norm_num
      next hw =>
        have eq := sum_sdiff (f := fun z => sgn (w ⬝ᵥ z)) (subset_univ s)
        rw [hx,sum_singleton,sum_sign,ite_eq_right hw] at eq
        rw [eq_neg_of_add_eq_zero_right eq,abs_mul,abs_neg,abs_sgn,hc]
        apply power_le <;> norm_num
    refine (sum_le_sum (s := univ) (fun w _ => hb w)).trans ?_
    rw [← add_sum_erase _ _ (mem_univ 0)]
    have ne : ∀ w ∈ (univ : Finset (Cube I)).erase 0, w ≠ 0 :=
      fun w hw => (mem_erase.mp hw).1
    rw [sum_congr rfl (fun w hw => ite_eq_right (ne w hw)),sum_const,
      card_erase_of_mem (mem_univ _),card_univ,hc]
    norm_num
  have hu : s = univ := eq_univ_of_card s (by omega)
  subst s
  simp only [mass, coeff_ind, sum_sign, hc, mul_ite, mul_zero]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · norm_num
  · intro w _ hw
    simp [hw,Real.zero_rpow (show exponent ≠ 0 by norm_num [exponent])]

end QromOT.BatchOT.Grouped.Walsh
