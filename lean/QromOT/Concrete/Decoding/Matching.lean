module

public import QromOT.Concrete.Decoding.Formula
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The decoding failure bound: the matching bound

The exponential moment of a pair of noise coordinates is an expectation of a product of edge
factors `f_e(y_{α e}, y_{β e})` over i.i.d. vertex values `y`. When the edges split into two
colour classes, each a matching (no vertex meets two edges of one class), one Cauchy–Schwarz
between the classes and independence within a class bound it by `Π_e ‖f_e‖_{L²(ν⊗ν)}`.

## Main results

* `sum_comp_injective`: a function of the values at an injectively indexed family of vertices
  has the same average under the product law on all vertices as under the product law on the
  family.
* `sum_prod_edges`: over a matching, the product of edge factors averages to the product of
  their averages.
* `matching_bound` **(the matching bound)**: Finner's inequality for a 2-regular graph with a
  proper edge 2-colouring.
* `shift_colouring`: the shift graph on `ℤ/512` (edge `e` joins `k - e` and `l - e`) is
  2-colourable into matchings.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset
open scoped BigOperators

/-- **Marginal of a product law.** For an injective `p : I → V` and i.i.d. vertex values of law
`ν` (`∑ ν = 1`), a function `G` of the values `y ∘ p` averages over `V → X` as over `I → X`:
the values off the range of `p` integrate to `1`. -/
theorem sum_comp_injective {V I X : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] [Fintype X]
    (ν : X → ℝ) (hν1 : ∑ x, ν x = 1) (p : I → V) (hp : Function.Injective p)
    (G : (I → X) → ℝ) :
    ∑ y : V → X, (∏ v, ν (y v)) * G (fun i => y (p i)) =
      ∑ z : I → X, (∏ i, ν (z i)) * G z := by
  classical
  let P : V → Prop := fun v => v ∈ Set.range p
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => X)
  let A : ({v // P v} → X) → ℝ := fun w =>
    (∏ v, ν (w v)) * G (fun i => w ⟨p i, Set.mem_range_self i⟩)
  let B : ({v // ¬P v} → X) → ℝ := fun w => ∏ v, ν (w v)
  have hB : ∑ w, B w = 1 := by
    simp only [B]
    rw [← Fintype.prod_sum (fun (_ : {v // ¬P v}) x => ν x)]
    simp [hν1]
  let f : I ≃ {v // P v} := Equiv.ofBijective (fun i => ⟨p i, Set.mem_range_self i⟩)
    ⟨fun a b h => hp (congrArg Subtype.val h), fun ⟨v, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  calc ∑ y : V → X, (∏ v, ν (y v)) * G (fun i => y (p i))
      = ∑ y : V → X, A (e y).1 * B (e y).2 := by
        refine Fintype.sum_congr _ _ fun y => ?_
        simp only [A, B, e, Equiv.piEquivPiSubtypeProd_apply]
        rw [← Fintype.prod_subtype_mul_prod_subtype P (fun v => ν (y v)), mul_right_comm]
        congr
        exact Subsingleton.elim _ _
    _ = ∑ w : ({v // P v} → X) × ({v // ¬P v} → X), A w.1 * B w.2 :=
        e.sum_comp (fun w => A w.1 * B w.2)
    _ = ∑ w, A w := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, hB, mul_one]
    _ = ∑ z : I → X, (∏ i, ν (z i)) * G z := by
        refine Fintype.sum_equiv (f.symm.arrowCongr (Equiv.refl X)) _ _ fun w => ?_
        simp only [A, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
          Function.comp_apply, id]
        rw [← Equiv.prod_comp f (fun v => ν (w v))]
        rfl

/-- **Independence within a matching.** If the endpoint map `(e, s) ↦ if s then α e else β e`
is injective on `S × Bool`, the product of edge factors over `S` averages, under i.i.d. vertex
values of law `ν`, to the product of the `ν ⊗ ν` averages of the factors. -/
theorem sum_prod_edges {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
    (ν : X → ℝ) (hν1 : ∑ x, ν x = 1) (α β : E → V) (S : Finset E)
    (hS : ∀ e ∈ S, ∀ e' ∈ S, ∀ s s' : Bool,
      (if s then α e else β e) = (if s' then α e' else β e') → e = e' ∧ s = s')
    (h : E → X → X → ℝ) :
    ∑ y : V → X, (∏ v, ν (y v)) * ∏ e ∈ S, h e (y (α e)) (y (β e)) =
      ∏ e ∈ S, ∑ a, ∑ b, ν a * ν b * h e a b := by
  classical
  let p : S × Bool → V := fun es => if es.2 then α es.1 else β es.1
  have hp : Function.Injective p := by
    rintro ⟨⟨e, he⟩, s⟩ ⟨⟨e', he'⟩, s'⟩ hee
    obtain ⟨h1, h2⟩ := hS e he e' he' s s' hee
    subst h1
    subst h2
    rfl
  let eqv : (S × Bool → X) ≃ (S → X × X) :=
    { toFun := fun z e => (z (e, true), z (e, false))
      invFun := fun w i => if i.2 then (w i.1).1 else (w i.1).2
      left_inv := fun z => by
        funext ⟨e, s⟩
        cases s <;> rfl
      right_inv := fun w => by
        funext e
        rfl }
  calc ∑ y : V → X, (∏ v, ν (y v)) * ∏ e ∈ S, h e (y (α e)) (y (β e))
      = ∑ y : V → X, (∏ v, ν (y v)) *
          (fun z : S × Bool → X => ∏ e : S, h e (z (e, true)) (z (e, false)))
            (fun i => y (p i)) := by
        refine Fintype.sum_congr _ _ fun y => ?_
        rw [← Finset.prod_coe_sort S]
        rfl
    _ = ∑ z : S × Bool → X, (∏ i, ν (z i)) * ∏ e : S, h e (z (e, true)) (z (e, false)) := by
        convert sum_comp_injective ν hν1 p hp
          (fun z : S × Bool → X => ∏ e : S, h e (z (e, true)) (z (e, false)))
    _ = ∑ w : S → X × X, ∏ e : S, (ν (w e).1 * ν (w e).2 * h e (w e).1 (w e).2) := by
        refine Fintype.sum_equiv eqv _ _ fun z => ?_
        rw [Fintype.prod_prod_type]
        simp only [Fintype.prod_bool, ← prod_mul_distrib]
        rfl
    _ = ∏ e : S, ∑ ab : X × X, ν ab.1 * ν ab.2 * h e ab.1 ab.2 :=
        (Fintype.prod_sum (fun (e : S) (ab : X × X) => ν ab.1 * ν ab.2 * h e ab.1 ab.2)).symm
    _ = ∏ e ∈ S, ∑ a, ∑ b, ν a * ν b * h e a b := by
        rw [← Finset.prod_coe_sort S]
        simp only [Fintype.sum_prod_type]

/-- **The matching bound** (Finner's inequality for a 2-regular graph with a proper edge
2-colouring). Vertices `V` carry i.i.d. values of law `ν`; edge `e` joins `α e` and `β e`. If
within each colour class all endpoints are distinct (`hcol`), then one Cauchy–Schwarz between the
two classes, and independence within a class, give
`E Π_e f_e(y_{α e}, y_{β e}) ≤ Π_e ‖f_e‖_{L²(ν⊗ν)}`. -/
theorem matching_bound {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype X] (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (α β : E → V) (col : E → Bool)
    (hcol : ∀ e e' : E, col e = col e' → ∀ s s' : Bool,
      (if s then α e else β e) = (if s' then α e' else β e') → e = e' ∧ s = s')
    (f : E → X → X → ℝ) :
    ∑ y : V → X, (∏ v, ν (y v)) * ∏ e, f e (y (α e)) (y (β e)) ≤
      ∏ e, Real.sqrt (∑ a, ∑ b, ν a * ν b * f e a b ^ 2) := by
  classical
  set W : (V → X) → ℝ := fun y => ∏ v, ν (y v) with hWdef
  have hW : ∀ y, 0 ≤ W y := fun y => prod_nonneg fun v _ => hν _
  set N : E → ℝ := fun e => ∑ a, ∑ b, ν a * ν b * f e a b ^ 2 with hNdef
  have hN : ∀ e, 0 ≤ N e := fun e =>
    sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hν a) (hν b)) (sq_nonneg _)
  set S1 : Finset E := univ.filter (fun e => col e = true) with hS1
  set S0 : Finset E := univ.filter (fun e => ¬col e = true) with hS0
  set P : Finset E → (V → X) → ℝ := fun S y => ∏ e ∈ S, f e (y (α e)) (y (β e)) with hPdef
  -- Independence within one colour class.
  have hfac : ∀ S : Finset E, (∀ e ∈ S, ∀ e' ∈ S, col e = col e') →
      ∑ y, W y * P S y ^ 2 = ∏ e ∈ S, N e := by
    intro S hS
    simp only [hWdef, hPdef, hNdef, ← prod_pow]
    exact sum_prod_edges ν hν1 α β S
      (fun e he e' he' s s' hh => hcol e e' (hS e he e' he') s s' hh) (fun e a b => f e a b ^ 2)
  have h1 := hfac S1 (fun e he e' he' => by
    simp only [hS1, mem_filter, mem_univ, true_and] at he he'
    rw [he, he'])
  have h0 := hfac S0 (fun e he e' he' => by
    simp only [hS0, mem_filter, mem_univ, true_and, Bool.not_eq_true] at he he'
    rw [he, he'])
  -- Split the product by colour.
  have hsplit : ∀ y, ∏ e, f e (y (α e)) (y (β e)) = P S1 y * P S0 y := fun y =>
    (prod_filter_mul_prod_filter_not univ (fun e => col e = true) _).symm
  -- Cauchy–Schwarz between the two classes.
  have hCS : (∑ y, W y * (P S1 y * P S0 y)) ^ 2 ≤
      (∑ y, W y * P S1 y ^ 2) * ∑ y, W y * P S0 y ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun y => √(W y) * P S1 y) (fun y => √(W y) * P S0 y)
    have e1 : ∀ y, √(W y) * P S1 y * (√(W y) * P S0 y) = W y * (P S1 y * P S0 y) := fun y => by
      have := Real.mul_self_sqrt (hW y)
      calc √(W y) * P S1 y * (√(W y) * P S0 y) = (√(W y) * √(W y)) * (P S1 y * P S0 y) := by
            ring
        _ = _ := by rw [this]
    have e2 : ∀ (S : Finset E) y, (√(W y) * P S y) ^ 2 = W y * P S y ^ 2 := fun S y => by
      rw [mul_pow, Real.sq_sqrt (hW y)]
    simp only [e1, e2] at this
    exact this
  calc ∑ y : V → X, (∏ v, ν (y v)) * ∏ e, f e (y (α e)) (y (β e))
      = ∑ y, W y * (P S1 y * P S0 y) := by
        refine sum_congr rfl fun y _ => ?_
        rw [hsplit y]
    _ ≤ |∑ y, W y * (P S1 y * P S0 y)| := le_abs_self _
    _ ≤ √((∑ y, W y * P S1 y ^ 2) * ∑ y, W y * P S0 y ^ 2) := Real.abs_le_sqrt hCS
    _ = (∏ e ∈ S1, √(N e)) * ∏ e ∈ S0, √(N e) := by
        rw [h1, h0, Real.sqrt_mul (prod_nonneg fun e _ => hN e),
          Real.sqrt_prod _ (fun e _ => hN e), Real.sqrt_prod _ (fun e _ => hN e)]
    _ = ∏ e, Real.sqrt (∑ a, ∑ b, ν a * ν b * f e a b ^ 2) :=
        prod_filter_mul_prod_filter_not univ (fun e => col e = true) _

/-- In the shift graph of a nonzero shift `d` of `ℤ/512`, with `2^a ∥ d`, bit `a` of `e + d`
differs from bit `a` of `e`. -/
theorem exists_bit_flip (d : Fin 512) (hd : d ≠ 0) :
    ∃ col : Fin 512 → Bool, ∀ e : Fin 512, col (e + d) ≠ col e := by
  have hd0 : d.val ≠ 0 := fun h => hd (Fin.ext h)
  obtain ⟨a, D, hD, hdD⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  have hlt : d.val < 512 := d.isLt
  have hpos : 0 < D := hD.pos
  have ha : a ≤ 8 := by
    by_contra h
    have h9 : 2 ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ a ≤ d.val := by
      rw [hdD]
      exact Nat.le_mul_of_pos_right _ hpos
    norm_num at h9
    omega
  refine ⟨fun e => decide (e.val / 2 ^ a % 2 = 1), fun e => ?_⟩
  have h512 : (512 : ℕ) = 2 ^ a * (2 * 2 ^ (8 - a)) := by
    rw [← pow_succ', ← pow_add]
    have : a + (8 - a + 1) = 9 := by omega
    rw [this]
    norm_num
  have hpa : 0 < 2 ^ a := by positivity
  have hmod : ∀ x : ℕ, x % 512 / 2 ^ a % 2 = x / 2 ^ a % 2 := by
    intro x
    rw [h512, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
  have hval : (e + d).val / 2 ^ a % 2 = (e.val / 2 ^ a + D) % 2 := by
    rw [Fin.val_add, hmod, hdD, Nat.add_mul_div_left _ _ hpa]
  obtain ⟨r, hr⟩ := hD
  show decide ((e + d).val / 2 ^ a % 2 = 1) ≠ decide (e.val / 2 ^ a % 2 = 1)
  rw [hval]
  by_cases hq : e.val / 2 ^ a % 2 = 1
  · have : ¬((e.val / 2 ^ a + D) % 2 = 1) := by omega
    simp [hq, this]
  · have : (e.val / 2 ^ a + D) % 2 = 1 := by omega
    simp [hq, this]

/-- **The shift graph is 2-colourable into matchings.** Edge `e` of `ℤ/512` joins `k - e` and
`l - e`. With `2^a ∥ (l - k)` (`a ≤ 8`), colour `e` by bit `a` of `e`: `e` and `e + (l - k)`
differ in bit `a`, so each vertex meets one edge of each colour. -/
theorem shift_colouring (k l : Fin 512) (hkl : k ≠ l) :
    ∃ col : Fin 512 → Bool, ∀ e e' : Fin 512, col e = col e' → ∀ s s' : Bool,
      (if s then k - e else l - e) = (if s' then k - e' else l - e') → e = e' ∧ s = s' := by
  have hd : l - k ≠ 0 := fun h => hkl (sub_eq_zero.1 h).symm
  obtain ⟨col, hcol⟩ := exists_bit_flip (l - k) hd
  refine ⟨col, fun e e' hc s s' heq => ?_⟩
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
  · exact ⟨sub_right_injective heq, rfl⟩
  · exfalso
    have he : e = e' + (l - k) := by
      calc e = l - (l - e) := by abel
        _ = l - (k - e') := by rw [heq]
        _ = e' + (l - k) := by abel
    exact hcol e' (he ▸ hc)
  · exfalso
    have he : e' = e + (l - k) := by
      calc e' = l - (l - e') := by abel
        _ = l - (k - e) := by rw [heq]
        _ = e + (l - k) := by abel
    exact hcol e (he ▸ hc.symm)
  · exact ⟨sub_right_injective heq, rfl⟩

end QromOT.BatchOT.DecBound
