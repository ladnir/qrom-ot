module

public import QromOT.Grouped.Score
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Charging the discarded branches

Selection of a maximum score is a proof device. It may depend on the
classical packet and the table but not on later encryption randomness.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

open Finset
open scoped BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The six unordered pairs for four choices are counted twice here. -/
theorem discard_pointwise (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (keep : A)
    (hk : ∀ a, f a ≤ f keep) :
    2 * ∑ a ∈ univ.erase keep, f a ≤ ∑ a, ∑ b ∈ univ.erase a, min (f a) (f b) := by
  rw [← sum_erase_add _ _ (mem_univ keep), two_mul]
  apply add_le_add
  · refine sum_le_sum fun a ha => ?_
    have hka : keep ∈ univ.erase a := mem_erase.mpr
      ⟨Ne.symm (mem_erase.mp ha).1, mem_univ _⟩
    exact le_trans (min_eq_left (hk a)).symm.le
      (single_le_sum (f := fun b => min (f a) (f b))
        (fun b _ => le_min (hf a) (hf b)) hka)
  · exact sum_le_sum fun a _ => (min_eq_right (hk a)).symm.le

variable {Ω : Type*} [Fintype Ω]

/-- The choice of which branch to keep can be made separately at each
outcome. Only fixed, nonadaptive pairs occur in the hypotheses. -/
theorem discard_expected (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (f : Ω → A → ℝ) (hf : ∀ x a, 0 ≤ f x a)
    (keep : Ω → A) (hk : ∀ x a, f x a ≤ f x (keep x)) {loss : ℝ}
    (hpair : ∀ a b, a ≠ b → ∑ x, p x * min (f x a) (f x b) ≤ loss) :
    (∑ x, p x * ∑ a ∈ univ.erase (keep x), f x a) ≤
      (Fintype.card A : ℝ) * (↑(Fintype.card A - 1) : ℝ) / 2 * loss := by
  have h : 2 * (∑ x, p x * ∑ a ∈ univ.erase (keep x), f x a) ≤
      (Fintype.card A : ℝ) * (↑(Fintype.card A - 1) : ℝ) * loss := by
    calc
      _ ≤ ∑ x, ∑ a, ∑ b ∈ univ.erase a, p x * min (f x a) (f x b) := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [mul_left_comm]
        simpa only [mul_sum] using
          mul_le_mul_of_nonneg_left (discard_pointwise _ (hf x) _ (hk x)) (hp x)
      _ ≤ ∑ a : A, ∑ _b ∈ univ.erase a, loss := by
        rw [sum_comm]
        refine sum_le_sum fun a _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun b hb => hpair a b (Ne.symm (mem_erase.mp hb).1)
      _ = _ := by simp [card_erase_of_mem, mul_assoc]
  linarith

/-- Clipping each discarded score at c incurs an additive cost c per
discarded branch. The excesses are paid for by the pairwise estimate. -/
theorem clip_discard (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (e : Ω → A → ℝ) (keep : Ω → A) (hk : ∀ x a, e x a ≤ e x (keep x))
    (c : ℝ) {loss : ℝ}
    (hpair : ∀ a b, a ≠ b → ∑ x, p x *
      min (max (e x a - c) 0) (max (e x b - c) 0) ≤ loss) :
    (∑ x, p x * ∑ a ∈ univ.erase (keep x), e x a) ≤
      (↑(Fintype.card A - 1) : ℝ) * c +
      (Fintype.card A : ℝ) * (↑(Fintype.card A - 1) : ℝ) / 2 * loss := by
  let f (x : Ω) (a : A) := max (e x a - c) 0
  have hm (x : Ω) (a : A) : f x a ≤ f x (keep x) :=
    max_le_max (sub_le_sub_right (hk x a) c) le_rfl
  have he := discard_expected p hp f (fun _ _ => le_max_right ..) keep hm hpair
  refine le_trans ?_ (add_le_add (le_refl _) he)
  have ht' : (↑(Fintype.card A - 1) : ℝ) * c =
      ∑ x, p x * ∑ _a ∈ univ.erase (keep x), c := by
    simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    rw [← sum_mul, ht, one_mul]
  rw [ht', ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (hp x)
  exact sub_le_iff_le_add'.mp (le_max_left ..)

end QromOT.BatchOT.Grouped
