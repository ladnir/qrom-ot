module

public import QromOT.Grouped.Retain

/-! # The loss above a public clipping threshold -/

@[expose] public section

namespace QromOT.BatchOT.Grouped.Cells

open scoped BigOperators

variable {A K P X : Type} {V : X → Type} {C : Cells A K P X V}
  [DecidableEq A] [DecidableEq X] [Fintype K]

/-- The mean-square hypothesis concerns one freshly sampled key, with
arbitrary other keys. The score is allowed to read setup information. -/
theorem clip_fresh (s : Score A K V)
    (hs : ∀ T k a, s T k a ≤ 1)
    (hside : ∀ T a p (v : V (C.f a p)), s (Function.update T (C.f a p) v) = s T)
    {τ c : ℝ} (hc : 0 < c)
    (hme : ∀ T k a, (𝔼 v : K, s T (Function.update k a v) a ^ 2) ≤ τ^2) :
    C.Fresh (fun T k a => max (s T k a - c) 0) (τ^2 / (4*c)) where
  nonneg := fun _ _ _ => le_max_right ..
  le_one := fun T k a => max_le (le_trans (sub_le_self _ hc.le) (hs T k a)) zero_le_one
  side := by intro T a p v; rw [hside]
  mean := by
    intro T k a
    calc
      _ ≤ 𝔼 v : K, s T (Function.update k a v) a ^ 2 / (4*c) := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (by positivity)
        apply max_le _ (by positivity)
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (s T (Function.update k a v) a - 2*c)]
      _ = (𝔼 v : K, s T (Function.update k a v) a ^ 2) / (4*c) := by
        simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (hme _ _ _) (by positivity)

end QromOT.BatchOT.Grouped.Cells
