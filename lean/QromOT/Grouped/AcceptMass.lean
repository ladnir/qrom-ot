import QromOT.Grouped.LastMove

/-! # Charging only the mass of passing checks -/

noncomputable section
namespace QromOT.BatchOT.Grouped
open Cslib.Probability Cslib.Probability.PMF
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
  (s : Finset A) [Nonempty ↥s] (f g : A → PMF B)

omit [Fintype B] in
theorem pass_component (h : ∀ a ∉ s, f a = g a) (b : B) :
    (((𝒰 A).bind f) b).toReal - (((𝒰 A).bind g) b).toReal =
      (s.card : ℝ) / Fintype.card A *
      ((((𝒰 ↥s).bind fun a => f a.val) b).toReal -
       (((𝒰 ↥s).bind fun a => g a.val) b).toReal) := by
  simp only [bind_apply_toReal, uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_coe, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [← Finset.sum_subset (Finset.subset_univ s) (by
    intro a _ ha
    rw [h a ha,sub_self,mul_zero])]
  rw [← Finset.sum_attach, Finset.attach_eq_univ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hpos : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_coe s ▸ Fintype.card_pos (α := ↥s)).ne'
  field_simp

theorem pass_distance (h : ∀ a ∉ s, f a = g a) :
    dist ((𝒰 A).bind f) ((𝒰 A).bind g) =
      (s.card : ℝ) / Fintype.card A *
      dist ((𝒰 ↥s).bind fun a => f a.val) ((𝒰 ↥s).bind fun a => g a.val) := by
  simp only [dist_eq, pass_component s f g h, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ s.card / (Fintype.card A : ℝ) by positivity),
    ← Finset.mul_sum, mul_div_assoc]

end QromOT.BatchOT.Grouped
