import EchoOT.Compressed.AsymCorrect38
import EchoOT.Compressed.AsymStat38

/-! # Conditional leftover hashing with a pointwise test bound

The signed mass subtracts the law with the same public observation and a
fresh uniform answer. The off-diagonal terms of its second moment are
nonpositive by universality. The resulting bound holds simultaneously
for every bounded test at each fixed key.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace EchoOT.BatchOT.FS.Growing38.LHL

private theorem centered_sum {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (a b : V) :
    (∑ v : V, ((if v = a then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹) *
      ((if v = b then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹)) =
      (if a = b then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp [ite_mul, mul_ite, hn, eq_comm]

private theorem indicator_product {U V : Type} [Fintype U] [Fintype V] [Nonempty V] [DecidableEq V]
    (a b : U) (c d : V) :
    (∑ z : U × V,
      (if z.1 = a then ((if z.2 = c then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹) else 0) *
      (if z.1 = b then ((if z.2 = d then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹) else 0)) =
    if a = b then (if c = d then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_irrel]
  simp [centered_sum]

private theorem eval_centered {U V : Type} [Fintype U] [Fintype V] [Nonempty V] [DecidableEq V]
    (a : U) (c : V) (f : U → V → ℝ) :
    (∑ z : U × V, (if z.1 = a then ((if z.2 = c then (1 : ℝ) else 0) -
      (Fintype.card V : ℝ)⁻¹) else 0) * f z.1 z.2) =
      f a c - (𝔼 v : V, f a v) := by
  rw [Fintype.sum_prod_type]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_irrel]
  simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.expect, ite_mul,
    NNRat.smul_def]

theorem leftover {K X U V : Type} [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] [DecidableEq V]
    (g : X → U) (h : K → X → V)
    (univ : ∀ x y, x ≠ y →
      (𝔼 k : K, if h k x = h k y then (1 : ℝ) else 0) ≤ 1 / Fintype.card V) :
    ∃ e : K → ℝ, (∀ k, 0 ≤ e k) ∧
      (∀ k (f : U → V → ℝ), (∀ u v, 0 ≤ f u v) → (∀ u v, f u v ≤ 1) →
        |(𝔼 x : X, f (g x) (h k x)) - (𝔼 x : X, 𝔼 v : V, f (g x) v)| ≤ e k) ∧
      (𝔼 k : K, e k ^ 2) ≤ (Fintype.card U : ℝ) * Fintype.card V / Fintype.card X := by
  let w (k : K) (x : X) (z : U × V) : ℝ :=
    if z.1 = g x then ((if z.2 = h k x then 1 else 0) - (Fintype.card V : ℝ)⁻¹) else 0
  let m (k : K) (z : U × V) : ℝ := 𝔼 x : X, w k x z
  let e (k : K) := ∑ z : U × V, |m k z|
  refine ⟨e, fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_, ?_⟩
  · intro k f h₀ h₁
    have he :
        (∑ z : U × V, m k z * f z.1 z.2) =
        (𝔼 x : X, f (g x) (h k x)) - (𝔼 x : X, 𝔼 v : V, f (g x) v) := by
      simp_rw [m, Finset.expect_mul]
      rw [← Finset.expect_sum_comm]
      simp_rw [w, eval_centered, Finset.expect_sub_distrib]
    rw [← he]
    calc
      _ ≤ ∑ z : U × V, |m k z * f z.1 z.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ e k := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_of_nonneg (h₀ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (h₁ _ _)
  · have he (k : K) : e k ^ 2 ≤ (Fintype.card U : ℝ) * Fintype.card V *
        ∑ z : U × V, m k z ^ 2 := by
      simpa [e, abs_sq, Fintype.card_prod, Nat.cast_mul, mul_comm] using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (U × V))
          (fun z => |m k z|) (fun _ => (1 : ℝ)))
    have hm : (𝔼 k : K, ∑ z : U × V, m k z ^ 2) ≤ (Fintype.card X : ℝ)⁻¹ := by
      have heq (k : K) :
          (∑ z : U × V, m k z ^ 2) =
            𝔼 x : X, 𝔼 y : X,
              if g x = g y then (if h k x = h k y then (1 : ℝ) else 0) -
                (Fintype.card V : ℝ)⁻¹ else 0 := by
        simp_rw [m, pow_two, Finset.expect_mul_expect, ← Finset.expect_sum_comm,
          w, indicator_product]
      simp_rw [heq]
      rw [Finset.expect_comm]
      simp_rw [Finset.expect_comm (s := (Finset.univ : Finset K))]
      calc
        _ ≤ 𝔼 x : X, 𝔼 y : X, if x = y then (1 : ℝ) else 0 := by
          refine Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ => ?_
          by_cases hxy : x = y
          · subst y
            simp [inv_nonneg]
          · by_cases hg : g x = g y
            · simpa [hxy, hg, Finset.expect_sub_distrib, Fintype.expect_const,
                sub_nonpos, one_div] using univ x y hxy
            · simp [hxy, hg]
        _ = _ := by
          simp [Finset.expect,
            NNRat.smul_def]
    calc
      _ ≤ 𝔼 k : K, ((Fintype.card U : ℝ) * Fintype.card V) *
          ∑ z : U × V, m k z ^ 2 := Finset.expect_le_expect fun k _ => he k
      _ = ((Fintype.card U : ℝ) * Fintype.card V) *
          (𝔼 k : K, ∑ z : U × V, m k z ^ 2) := Finset.mul_expect .. |>.symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr

end EchoOT.BatchOT.FS.Growing38.LHL
