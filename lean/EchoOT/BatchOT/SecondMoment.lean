module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field

/-!
# Hiding one target with the sibling present: a second-moment bound

A tape `y : Y` and coins `c : C` give a retained output `g y c : U` (head and sibling tail).
A target key `k : K` (key, offset and rounding coins) turns the tape into the target tail
`f k y : V`. When, for distinct tapes, the two targets are independent and uniform over `k`
(`pair`), the joint law `real k` of `(g y c, f k y)` is on average close to the law `ideal` that
pairs the same retained part with an independent uniform target:

* `mean_sq_sum`: `𝔼 k, ∑ p, (real k p - ideal p)² ≤ 1 / |Y|` (collision expansion);
* `mean_sq_tv`: `𝔼 k, tv k² ≤ |U| |V| / (4 |Y|)` (Cauchy–Schwarz);
* `mean_tv`: `𝔼 k, tv k ≤ ½ √(|U| |V| / |Y|)` (Jensen).

`tau_small` evaluates the bound at the protocol's sizes `|U| |V| = 360¹⁰²⁴ 8⁵⁶²` and
`|Y| = 133¹⁵³⁶`.
-/

@[expose] public section

namespace EchoOT.BatchOT.SecondMoment

open Finset
open Fintype (card)
open scoped BigOperators

variable {Y C K U V : Type*} [Fintype Y] [Fintype C] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]

/-- The real joint law of retained output and target tail under target key `k`. -/
noncomputable def real (g : Y → C → U) (f : K → Y → V) (k : K) (p : U × V) : ℝ :=
  (#{x : Y × C | g x.1 x.2 = p.1 ∧ f k x.1 = p.2} : ℝ) / (card Y * card C)

/-- The ideal law: the same retained output with an independent uniform target. -/
noncomputable def ideal (g : Y → C → U) (p : U × V) : ℝ :=
  (#{x : Y × C | g x.1 x.2 = p.1} : ℝ) / (card Y * card C) / card V

/-- Variation distance between the real and the ideal law. -/
noncomputable def tv (g : Y → C → U) (f : K → Y → V) (k : K) : ℝ :=
  (1 / 2) * ∑ p : U × V, |real g f k p - ideal g p|

/-- The centred target indicator `[f k y = v] - 1 / |V|`. -/
noncomputable def cind (f : K → Y → V) (k : K) (y : Y) (v : V) : ℝ :=
  (if f k y = v then 1 else 0) - 1 / card V

omit [Fintype K] [Fintype U] in
lemma real_sub_ideal (g : Y → C → U) (f : K → Y → V) (k : K) (p : U × V) :
    real g f k p - ideal g p =
      (∑ x : Y × C, if g x.1 x.2 = p.1 then cind f k x.1 p.2 else 0) / (card Y * card C) := by
  have h : ∀ x : Y × C, (if g x.1 x.2 = p.1 then cind f k x.1 p.2 else 0) =
      (if g x.1 x.2 = p.1 ∧ f k x.1 = p.2 then 1 else 0) -
        (if g x.1 x.2 = p.1 then 1 else 0) / card V := by
    intro x
    by_cases hA : g x.1 x.2 = p.1 <;> by_cases hB : f k x.1 = p.2 <;> simp [cind, hA, hB]
  simp only [real, ideal, natCast_card_filter, h, sum_sub_distrib, ← sum_div]
  ring

omit [Fintype Y] [Fintype K] in
lemma sum_ind_mul (f : K → Y → V) (k : K) (y y' : Y) :
    ∑ v, (if f k y = v then (1 : ℝ) else 0) * (if f k y' = v then 1 else 0) =
      if f k y = f k y' then 1 else 0 := by
  rw [sum_eq_single (f k y)]
  · rcases eq_or_ne (f k y) (f k y') with h | h
    · simp [h]
    · simp [h, h.symm]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

omit [Fintype Y] [Fintype K] in
lemma sum_cind_mul [Nonempty V] (f : K → Y → V) (k : K) (y y' : Y) :
    ∑ v, cind f k y v * cind f k y' v = (if f k y = f k y' then 1 else 0) - 1 / card V := by
  have hV : (card V : ℝ) ≠ 0 := by positivity
  have e : ∀ v, cind f k y v * cind f k y' v =
      (if f k y = v then (1 : ℝ) else 0) * (if f k y' = v then 1 else 0) -
        (if f k y = v then 1 else 0) / card V - (if f k y' = v then 1 else 0) / card V +
          1 / (card V : ℝ) ^ 2 := by
    intro v; simp only [cind]; ring
  have s1 : ∀ w : Y, ∑ v, (if f k w = v then (1 : ℝ) else 0) = 1 := by simp
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_div, ← sum_div, sum_ind_mul, s1, s1, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype Y] in
lemma expect_ind_of_ne [Nonempty K] [Nonempty V] (f : K → Y → V)
    (pair : ∀ y y', y ≠ y' → ∀ v v',
      #{k | f k y = v ∧ f k y' = v'} * card V ^ 2 = card K)
    {y y' : Y} (hy : y ≠ y') :
    𝔼 k, (if f k y = f k y' then (1 : ℝ) else 0) = 1 / card V := by
  have hV : (card V : ℝ) ≠ 0 := by positivity
  have hK : (card K : ℝ) ≠ 0 := by positivity
  have split : ∀ k, (if f k y = f k y' then (1 : ℝ) else 0) =
      ∑ v, if f k y = v ∧ f k y' = v then 1 else 0 := by
    intro k
    rw [← sum_ind_mul]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : f k y = v <;> by_cases h2 : f k y' = v <;> simp [h1, h2]
  have each : ∀ v, 𝔼 k, (if f k y = v ∧ f k y' = v then (1 : ℝ) else 0) = 1 / card V ^ 2 := by
    intro v
    rw [expect_eq_sum_div_card, ← natCast_card_filter, card_univ]
    have h := pair y y' hy v v
    have h' : (#{k | f k y = v ∧ f k y' = v} : ℝ) * card V ^ 2 = card K := by exact_mod_cast h
    field_simp
    linarith
  simp only [split]
  rw [expect_sum_comm]
  simp only [each, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Second moment.** On average over the target key, the squared `ℓ²` distance between the real
and ideal laws is at most `1 / |Y|`. Only `pair` is needed. -/
theorem mean_sq_sum [Nonempty Y] [Nonempty C] [Nonempty K] [Nonempty V]
    (g : Y → C → U) (f : K → Y → V)
    (pair : ∀ y y', y ≠ y' → ∀ v v',
      #{k | f k y = v ∧ f k y' = v'} * card V ^ 2 = card K) :
    𝔼 k, ∑ p : U × V, (real g f k p - ideal g p) ^ 2 ≤ 1 / card Y := by
  classical
  have hY : (card Y : ℝ) ≠ 0 := by positivity
  have hC : (card C : ℝ) ≠ 0 := by positivity
  have hV : (0 : ℝ) < card V := by positivity
  let T : K → Y × C → Y × C → ℝ := fun k x x' =>
    if g x.1 x.2 = g x'.1 x'.2 then (if f k x.1 = f k x'.1 then 1 else 0) - 1 / card V else 0
  have key : ∀ k, ∑ p : U × V, (real g f k p - ideal g p) ^ 2 =
      (∑ x : Y × C, ∑ x' : Y × C, T k x x') / ((card Y : ℝ) * card C) ^ 2 := by
    intro k
    have hsq : ∀ p : U × V, (real g f k p - ideal g p) ^ 2 =
        (∑ x : Y × C, ∑ x' : Y × C, (if g x.1 x.2 = p.1 then cind f k x.1 p.2 else 0) *
          (if g x'.1 x'.2 = p.1 then cind f k x'.1 p.2 else 0)) /
            ((card Y : ℝ) * card C) ^ 2 := by
      intro p
      rw [real_sub_ideal, div_pow, sq, Finset.sum_mul_sum]
    rw [sum_congr rfl fun p _ => hsq p, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (g x.1 x.2)]
    · by_cases hg : g x.1 x.2 = g x'.1 x'.2
      · simp [T, hg, sum_cind_mul]
      · simp [T, hg, Ne.symm hg]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  have bound : ∀ x x' : Y × C, 𝔼 k, T k x x' ≤ if x.1 = x'.1 then 1 else 0 := by
    intro x x'
    by_cases hg : g x.1 x.2 = g x'.1 x'.2
    · simp only [T, hg, ite_true]
      rw [expect_sub_distrib, Finset.expect_const univ_nonempty]
      by_cases hy : x.1 = x'.1
      · simp only [hy, ite_true, Finset.expect_const univ_nonempty]
        have : (0 : ℝ) ≤ 1 / card V := by positivity
        linarith
      · rw [expect_ind_of_ne f pair hy]
        simp [hy]
    · simp only [T, hg, ite_false, Finset.expect_const univ_nonempty]
      split_ifs <;> norm_num
  have count1 : ∀ x : Y × C, ∑ x' : Y × C, (if x.1 = x'.1 then (1 : ℝ) else 0) = card C := by
    intro x
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have count : ∑ x : Y × C, ∑ x' : Y × C, (if x.1 = x'.1 then (1 : ℝ) else 0) =
      card Y * card C * card C := by
    simp only [count1, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  calc 𝔼 k, ∑ p : U × V, (real g f k p - ideal g p) ^ 2
      = (∑ x : Y × C, ∑ x' : Y × C, 𝔼 k, T k x x') / ((card Y : ℝ) * card C) ^ 2 := by
        simp only [key, ← expect_div]
        rw [expect_sum_comm]
        simp only [expect_sum_comm]
    _ ≤ (∑ x : Y × C, ∑ x' : Y × C, (if x.1 = x'.1 then (1 : ℝ) else 0)) /
          ((card Y : ℝ) * card C) ^ 2 := by
        gcongr with x _ x' _
        exact bound x x'
    _ = 1 / card Y := by
        rw [count]
        field_simp

/-- **Cauchy–Schwarz.** The mean squared variation distance is at most `|U| |V| / (4 |Y|)`. -/
theorem mean_sq_tv [Nonempty Y] [Nonempty C] [Nonempty K] [Nonempty V]
    (g : Y → C → U) (f : K → Y → V)
    (pair : ∀ y y', y ≠ y' → ∀ v v',
      #{k | f k y = v ∧ f k y' = v'} * card V ^ 2 = card K) :
    𝔼 k, tv g f k ^ 2 ≤ (card U * card V : ℝ) / (4 * card Y) := by
  have hY : (card Y : ℝ) ≠ 0 := by positivity
  have h : ∀ k, tv g f k ^ 2 ≤
      (card U * card V : ℝ) / 4 * ∑ p : U × V, (real g f k p - ideal g p) ^ 2 := by
    intro k
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (U × V)))
      (f := fun p => |real g f k p - ideal g p|)
    simp only [sq_abs, card_univ, Fintype.card_prod, Nat.cast_mul] at cs
    rw [tv, mul_pow]
    nlinarith
  calc 𝔼 k, tv g f k ^ 2
      ≤ 𝔼 k, (card U * card V : ℝ) / 4 * ∑ p : U × V, (real g f k p - ideal g p) ^ 2 :=
        expect_le_expect fun k _ => h k
    _ = (card U * card V : ℝ) / 4 * 𝔼 k, ∑ p : U × V, (real g f k p - ideal g p) ^ 2 := by
        rw [mul_expect]
    _ ≤ (card U * card V : ℝ) / 4 * (1 / card Y) := by
        gcongr
        exact mean_sq_sum g f pair
    _ = (card U * card V : ℝ) / (4 * card Y) := by
        field_simp

/-- **Jensen.** The mean variation distance is at most `½ √(|U| |V| / |Y|)`. -/
theorem mean_tv [Nonempty Y] [Nonempty C] [Nonempty K] [Nonempty V]
    (g : Y → C → U) (f : K → Y → V)
    (pair : ∀ y y', y ≠ y' → ∀ v v',
      #{k | f k y = v ∧ f k y' = v'} * card V ^ 2 = card K) :
    𝔼 k, tv g f k ≤ (1 / 2) * √(card U * card V / card Y) := by
  have hE : (𝔼 k, tv g f k) ^ 2 ≤ 𝔼 k, tv g f k ^ 2 := by
    have := expect_mul_sq_le_sq_mul_sq (univ : Finset K) (fun k => tv g f k) (fun _ => (1 : ℝ))
    simpa [Finset.expect_const univ_nonempty] using this
  have h2 : (2 * 𝔼 k, tv g f k) ^ 2 ≤ card U * card V / card Y := by
    have h := hE.trans (mean_sq_tv g f pair)
    have e : (card U * card V : ℝ) / (4 * card Y) = (card U * card V / card Y) / 4 := by ring
    rw [e] at h
    rw [mul_pow]
    linarith
  have := Real.abs_le_sqrt h2
  have := le_abs_self (2 * 𝔼 k, tv g f k)
  linarith

/-! ### Separate coins for the target

The target tail `f k y cv` also uses the sender's fresh target coins `cv : Cv`, which the retained
part `g y cu` does not use. Pair-uniformity `pairC` is only required after averaging over the key
and two independent coin draws. -/

section Coins

variable {Cu Cv : Type*} [Fintype Cu] [Fintype Cv]

/-- The real joint law when the target has its own coins. -/
noncomputable def realC (g : Y → Cu → U) (f : K → Y → Cv → V) (k : K) (p : U × V) : ℝ :=
  (#{x : Y × Cu × Cv | g x.1 x.2.1 = p.1 ∧ f k x.1 x.2.2 = p.2} : ℝ) /
    (card Y * card Cu * card Cv)

/-- The ideal law: the same retained output with an independent uniform target. -/
noncomputable def idealC (g : Y → Cu → U) (p : U × V) : ℝ :=
  (#{x : Y × Cu | g x.1 x.2 = p.1} : ℝ) / (card Y * card Cu) / card V

/-- Variation distance between `realC` and `idealC`. -/
noncomputable def tvC (g : Y → Cu → U) (f : K → Y → Cv → V) (k : K) : ℝ :=
  (1 / 2) * ∑ p : U × V, |realC g f k p - idealC g p|

/-- The target map with tape and target coins paired. -/
def fC (f : K → Y → Cv → V) (k : K) (z : Y × Cv) : V := f k z.1 z.2

omit [DecidableEq U] in
lemma sum_ite_and (a b : V) :
    ∑ v, (if a = v ∧ b = v then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
  rw [sum_eq_single a]
  · rcases eq_or_ne a b with h | h
    · simp [h]
    · simp [h, h.symm]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

lemma sum_prod_sum_prod {α β : Type*} [Fintype α] [Fintype β] (h : α × β → α × β → ℝ) :
    ∑ z, ∑ z', h z z' = ∑ a, ∑ a', ∑ b, ∑ b', h (a, b) (a', b') := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => Finset.sum_comm

omit [Fintype K] [Fintype U] in
lemma realC_sub_idealC [Nonempty Cv] [Nonempty V] (g : Y → Cu → U) (f : K → Y → Cv → V) (k : K)
    (p : U × V) :
    realC g f k p - idealC g p =
      (∑ z : (Y × Cu) × Cv, if g z.1.1 z.1.2 = p.1 then cind (fC f) k (z.1.1, z.2) p.2 else 0) /
        (card Y * card Cu * card Cv) := by
  have hV : (card V : ℝ) ≠ 0 := by positivity
  have hCv : (card Cv : ℝ) ≠ 0 := by positivity
  have hR : (#{x : Y × Cu × Cv | g x.1 x.2.1 = p.1 ∧ f k x.1 x.2.2 = p.2} : ℝ) =
      ∑ z : (Y × Cu) × Cv, if g z.1.1 z.1.2 = p.1 ∧ f k z.1.1 z.2 = p.2 then 1 else 0 := by
    rw [natCast_card_filter, ← (Equiv.prodAssoc Y Cu Cv).sum_comp]
    rfl
  have hI : ∑ z : (Y × Cu) × Cv, (if g z.1.1 z.1.2 = p.1 then (1 : ℝ) else 0) =
      card Cv * (#{x : Y × Cu | g x.1 x.2 = p.1} : ℝ) := by
    rw [natCast_card_filter, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : g a.1 a.2 = p.1 <;> simp [h]
  have h : ∀ z : (Y × Cu) × Cv, (if g z.1.1 z.1.2 = p.1 then cind (fC f) k (z.1.1, z.2) p.2 else 0) =
      (if g z.1.1 z.1.2 = p.1 ∧ f k z.1.1 z.2 = p.2 then 1 else 0) -
        (if g z.1.1 z.1.2 = p.1 then 1 else 0) / card V := by
    intro z
    by_cases hA : g z.1.1 z.1.2 = p.1 <;> by_cases hB : f k z.1.1 z.2 = p.2 <;>
      simp [cind, fC, hA, hB]
  rw [realC, idealC, hR, sum_congr rfl fun z _ => h z, sum_sub_distrib, ← Finset.sum_div, hI]
  field_simp

omit [DecidableEq U] [Fintype Y] in
lemma sum_expect_ind_of_ne [Nonempty K] [Nonempty V] (f : K → Y → Cv → V)
    (pairC : ∀ y y', y ≠ y' → ∀ v v',
      #{t : K × Cv × Cv | f t.1 y t.2.1 = v ∧ f t.1 y' t.2.2 = v'} * card V ^ 2 =
        card K * card Cv ^ 2)
    {y y' : Y} (hy : y ≠ y') :
    ∑ cv, ∑ cv', 𝔼 k, (if f k y cv = f k y' cv' then (1 : ℝ) else 0) =
      card Cv ^ 2 / card V := by
  have hV : (card V : ℝ) ≠ 0 := by positivity
  have hK : (card K : ℝ) ≠ 0 := by positivity
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  have e1 : ∑ cv, ∑ cv', ∑ k, (if f k y cv = f k y' cv' then (1 : ℝ) else 0) =
      ∑ t : K × Cv × Cv, if f t.1 y t.2.1 = f t.1 y' t.2.2 then 1 else 0 := by
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  have e2 : ∑ t : K × Cv × Cv, (if f t.1 y t.2.1 = f t.1 y' t.2.2 then (1 : ℝ) else 0) =
      ∑ v, (#{t : K × Cv × Cv | f t.1 y t.2.1 = v ∧ f t.1 y' t.2.2 = v} : ℝ) := by
    simp only [natCast_card_filter]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun t _ => (sum_ite_and _ _).symm
  have e3 : ∀ v, (#{t : K × Cv × Cv | f t.1 y t.2.1 = v ∧ f t.1 y' t.2.2 = v} : ℝ) =
      card K * card Cv ^ 2 / card V ^ 2 := by
    intro v
    rw [eq_div_iff (by positivity)]
    exact_mod_cast pairC y y' hy v v
  rw [e1, e2]
  simp only [e3, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Second moment with target coins.** -/
theorem mean_sq_sum_coins [Nonempty Y] [Nonempty Cu] [Nonempty Cv] [Nonempty K] [Nonempty V]
    (g : Y → Cu → U) (f : K → Y → Cv → V)
    (pairC : ∀ y y', y ≠ y' → ∀ v v',
      #{t : K × Cv × Cv | f t.1 y t.2.1 = v ∧ f t.1 y' t.2.2 = v'} * card V ^ 2 =
        card K * card Cv ^ 2) :
    𝔼 k, ∑ p : U × V, (realC g f k p - idealC g p) ^ 2 ≤ 1 / card Y := by
  classical
  have hY : (card Y : ℝ) ≠ 0 := by positivity
  have hCu : (card Cu : ℝ) ≠ 0 := by positivity
  have hCv : (card Cv : ℝ) ≠ 0 := by positivity
  have hV : (0 : ℝ) < card V := by positivity
  let N : ℝ := card Y * card Cu * card Cv
  let T : K → (Y × Cu) × Cv → (Y × Cu) × Cv → ℝ := fun k z z' =>
    if g z.1.1 z.1.2 = g z'.1.1 z'.1.2 then
      (if f k z.1.1 z.2 = f k z'.1.1 z'.2 then 1 else 0) - 1 / card V else 0
  have key : ∀ k, ∑ p : U × V, (realC g f k p - idealC g p) ^ 2 =
      (∑ z, ∑ z', T k z z') / N ^ 2 := by
    intro k
    have hsq : ∀ p : U × V, (realC g f k p - idealC g p) ^ 2 =
        (∑ z : (Y × Cu) × Cv, ∑ z' : (Y × Cu) × Cv,
          (if g z.1.1 z.1.2 = p.1 then cind (fC f) k (z.1.1, z.2) p.2 else 0) *
          (if g z'.1.1 z'.1.2 = p.1 then cind (fC f) k (z'.1.1, z'.2) p.2 else 0)) / N ^ 2 := by
      intro p
      rw [realC_sub_idealC, div_pow, sq, Finset.sum_mul_sum]
    rw [sum_congr rfl fun p _ => hsq p, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (g z.1.1 z.1.2)]
    · by_cases hg : g z.1.1 z.1.2 = g z'.1.1 z'.1.2
      · simp only [T, hg, ite_true]
        rw [sum_cind_mul]
        rfl
      · simp [T, hg, Ne.symm hg]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  have bound : ∀ a a' : Y × Cu, ∑ cv, ∑ cv', 𝔼 k, T k (a, cv) (a', cv') ≤
      if a.1 = a'.1 then (card Cv : ℝ) ^ 2 else 0 := by
    intro a a'
    by_cases hg : g a.1 a.2 = g a'.1 a'.2
    · simp only [T, hg, ite_true]
      simp only [expect_sub_distrib, Finset.expect_const univ_nonempty]
      by_cases hy : a.1 = a'.1
      · rw [show (a.1 = a'.1) = True from eq_true hy, ite_true]
        have h1 : ∀ cv cv', 𝔼 k, (if f k a.1 cv = f k a'.1 cv' then (1 : ℝ) else 0) -
            1 / card V ≤ 1 := by
          intro cv cv'
          have : 𝔼 k, (if f k a.1 cv = f k a'.1 cv' then (1 : ℝ) else 0) ≤ 1 :=
            expect_le univ_nonempty fun k _ => by split_ifs <;> norm_num
          have : (0 : ℝ) ≤ 1 / card V := by positivity
          linarith
        calc _ ≤ ∑ _cv : Cv, ∑ _cv' : Cv, (1 : ℝ) :=
              sum_le_sum fun cv _ => sum_le_sum fun cv' _ => h1 cv cv'
          _ = (card Cv : ℝ) ^ 2 := by simp [sq]
      · simp only [hy, ↓reduceIte]
        simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        rw [sum_expect_ind_of_ne f pairC hy]
        apply le_of_eq
        field_simp
        ring
    · simp only [T, hg, ite_false, Finset.expect_const univ_nonempty, sum_const_zero]
      split_ifs <;> positivity
  have count1 : ∀ a : Y × Cu, ∑ a' : Y × Cu, (if a.1 = a'.1 then (card Cv : ℝ) ^ 2 else 0) =
      card Cu * card Cv ^ 2 := by
    intro a
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have count : ∑ a : Y × Cu, ∑ a' : Y × Cu, (if a.1 = a'.1 then (card Cv : ℝ) ^ 2 else 0) =
      card Y * card Cu * (card Cu * card Cv ^ 2) := by
    simp only [count1, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  calc 𝔼 k, ∑ p : U × V, (realC g f k p - idealC g p) ^ 2
      = (∑ a, ∑ a', ∑ cv, ∑ cv', 𝔼 k, T k (a, cv) (a', cv')) / N ^ 2 := by
        simp only [key, ← expect_div]
        rw [expect_sum_comm]
        simp only [expect_sum_comm]
        rw [sum_prod_sum_prod (fun z z' => 𝔼 k, T k z z')]
    _ ≤ (∑ a : Y × Cu, ∑ a' : Y × Cu, (if a.1 = a'.1 then (card Cv : ℝ) ^ 2 else 0)) /
          N ^ 2 := by
        gcongr with a _ a' _
        exact bound a a'
    _ = 1 / card Y := by
        rw [count]
        simp only [N]
        field_simp

/-- **Cauchy–Schwarz with target coins.** -/
theorem mean_sq_tv_coins [Nonempty Y] [Nonempty Cu] [Nonempty Cv] [Nonempty K] [Nonempty V]
    (g : Y → Cu → U) (f : K → Y → Cv → V)
    (pairC : ∀ y y', y ≠ y' → ∀ v v',
      #{t : K × Cv × Cv | f t.1 y t.2.1 = v ∧ f t.1 y' t.2.2 = v'} * card V ^ 2 =
        card K * card Cv ^ 2) :
    𝔼 k, tvC g f k ^ 2 ≤ (card U * card V : ℝ) / (4 * card Y) := by
  have hY : (card Y : ℝ) ≠ 0 := by positivity
  have h : ∀ k, tvC g f k ^ 2 ≤
      (card U * card V : ℝ) / 4 * ∑ p : U × V, (realC g f k p - idealC g p) ^ 2 := by
    intro k
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (U × V)))
      (f := fun p => |realC g f k p - idealC g p|)
    simp only [sq_abs, card_univ, Fintype.card_prod, Nat.cast_mul] at cs
    rw [tvC, mul_pow]
    nlinarith
  calc 𝔼 k, tvC g f k ^ 2
      ≤ 𝔼 k, (card U * card V : ℝ) / 4 * ∑ p : U × V, (realC g f k p - idealC g p) ^ 2 :=
        expect_le_expect fun k _ => h k
    _ = (card U * card V : ℝ) / 4 * 𝔼 k, ∑ p : U × V, (realC g f k p - idealC g p) ^ 2 := by
        rw [mul_expect]
    _ ≤ (card U * card V : ℝ) / 4 * (1 / card Y) := by
        gcongr
        exact mean_sq_sum_coins g f pairC
    _ = (card U * card V : ℝ) / (4 * card Y) := by
        field_simp

/-- **Jensen with target coins.** -/
theorem mean_tv_coins [Nonempty Y] [Nonempty Cu] [Nonempty Cv] [Nonempty K] [Nonempty V]
    (g : Y → Cu → U) (f : K → Y → Cv → V)
    (pairC : ∀ y y', y ≠ y' → ∀ v v',
      #{t : K × Cv × Cv | f t.1 y t.2.1 = v ∧ f t.1 y' t.2.2 = v'} * card V ^ 2 =
        card K * card Cv ^ 2) :
    𝔼 k, tvC g f k ≤ (1 / 2) * √(card U * card V / card Y) := by
  have hE : (𝔼 k, tvC g f k) ^ 2 ≤ 𝔼 k, tvC g f k ^ 2 := by
    have := expect_mul_sq_le_sq_mul_sq (univ : Finset K) (fun k => tvC g f k) (fun _ => (1 : ℝ))
    simpa [Finset.expect_const univ_nonempty] using this
  have h2 : (2 * 𝔼 k, tvC g f k) ^ 2 ≤ card U * card V / card Y := by
    have h := hE.trans (mean_sq_tv_coins g f pairC)
    have e : (card U * card V : ℝ) / (4 * card Y) = (card U * card V / card Y) / 4 := by ring
    rw [e] at h
    rw [mul_pow]
    linarith
  have := Real.abs_le_sqrt h2
  have := le_abs_self (2 * 𝔼 k, tvC g f k)
  linarith

end Coins

/-- The protocol's sizes, as an exact natural-number inequality. -/
theorem tau_nat : (360 : ℕ) ^ 1024 * 8 ^ 562 * 2 ^ 454 ≤ 133 ^ 1536 := by
  decide +kernel

theorem tau_ratio : (360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536 ≤ 2 ^ (-454 : ℤ) := by
  have e : (2 : ℝ) ^ (-454 : ℤ) = 1 / 2 ^ 454 := by
    rw [show (-454 : ℤ) = -((454 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast tau_nat

/-- The hiding bound `τ = ½ √(360¹⁰²⁴ 8⁵⁶² / 133¹⁵³⁶)` is at most `2⁻²²⁸`. -/
theorem tau_small : (1 / 2) * √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536) ≤ 2 ^ (-228 : ℤ) := by
  have hsq : √((2 : ℝ) ^ (-454 : ℤ)) = 2 ^ (-227 : ℤ) := by
    rw [show (-454 : ℤ) = (-227) * 2 by norm_num, zpow_mul, zpow_two, Real.sqrt_mul_self]
    positivity
  have h : √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536) ≤ 2 ^ (-227 : ℤ) :=
    hsq ▸ Real.sqrt_le_sqrt tau_ratio
  calc (1 / 2) * √((360 ^ 1024 * 8 ^ 562 : ℝ) / 133 ^ 1536)
      ≤ (1 / 2) * 2 ^ (-227 : ℤ) := by gcongr
    _ = 2 ^ (-228 : ℤ) := by
        rw [show (-228 : ℤ) = -1 + -227 by norm_num, zpow_add₀ two_ne_zero]
        norm_num

end EchoOT.BatchOT.SecondMoment
