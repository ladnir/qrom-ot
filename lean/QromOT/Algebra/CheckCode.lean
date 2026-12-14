module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The check code of the batch OT

Check `j` of the receiver evaluates the polynomial with coefficient vector `p : Fin k → F`
at a fixed point `t j`, multiplies by a random field element `β j` (zero replaced by one) and
takes the trace to `𝔽₂`. In the protocol `F = GF(2⁶⁴)`, `k = 3` and `m = 1989`.

For two coefficient vectors `p ≠ q` with `q ≠ 0`, all but `2 (k - 1)` points are *good*
(`good_positions`), and at a good point the pair of check bits equals `(0, 1)` with
probability at least `1/4` over `β` (`pattern_at_good`). The lemma `card_pi_avoid_le` counts
independent coordinates that each avoid a set of density at most `c / d`.
-/

@[expose] public section

namespace QromOT.BatchOT.CheckCode

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {k m : ℕ}

/-- The trace from `F` to `𝔽₂`. -/
local notation "tr" => Algebra.trace (ZMod 2) F

/-- Replace zero by one. -/
def nz (β : F) : F := if β = 0 then 1 else β

/-- Evaluate the polynomial with coefficient vector `p` at `t`. -/
def evalPoly (p : Fin k → F) (t : F) : F := ∑ i, p i * t ^ (i : ℕ)

/-- The check bit `Tr(nz β · p(t))`. -/
noncomputable def checkBit (β t : F) (p : Fin k → F) : ZMod 2 := tr (nz β * evalPoly p t)

/-- The check bit as an `𝔽₂`-linear map of the coefficient vector. -/
noncomputable def checkFun (β t : F) : (Fin k → F) →ₗ[ZMod 2] ZMod 2 where
  toFun p := checkBit β t p
  map_add' p q := by
    simp only [checkBit, evalPoly, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add,
      map_add]
  map_smul' c p := by
    simp only [checkBit, evalPoly, Pi.smul_apply, RingHom.id_apply, smul_mul_assoc,
      ← Finset.smul_sum, mul_smul_comm, map_smul]

omit [Fintype F] in
@[simp] theorem checkFun_apply (β t : F) (p : Fin k → F) : checkFun β t p = checkBit β t p :=
  rfl

omit [Fintype F] [Algebra (ZMod 2) F] in
theorem nz_ne_zero (β : F) : nz β ≠ 0 := by
  unfold nz; split_ifs with h <;> simp [h]

omit [Fintype F] [Algebra (ZMod 2) F] in
theorem nz_of_ne_zero {β : F} (h : β ≠ 0) : nz β = β := by simp [nz, h]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem evalPoly_sub (p q : Fin k → F) (t : F) :
    evalPoly (p - q) t = evalPoly p t - evalPoly q t := by
  simp [evalPoly, sub_mul, Finset.sum_sub_distrib]

/-! ### Roots -/

/-- The polynomial with coefficient vector `p`. -/
noncomputable def toPoly (p : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.monomial (i : ℕ) (p i)

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem toPoly_coeff (p : Fin k → F) (i : Fin k) : (toPoly p).coeff i = p i := by
  classical
  simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Fin.val_eq_val, hj]
  · simp

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem eval_toPoly (p : Fin k → F) (t : F) : (toPoly p).eval t = evalPoly p t := by
  simp [toPoly, evalPoly, Polynomial.eval_finsetSum]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem toPoly_ne_zero {p : Fin k → F} (hp : p ≠ 0) : toPoly p ≠ 0 := by
  intro h
  apply hp
  funext i
  rw [← toPoly_coeff p i, h]
  simp

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
theorem natDegree_toPoly_le (p : Fin k → F) : (toPoly p).natDegree ≤ k - 1 := by
  unfold toPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

omit [Fintype F] [Algebra (ZMod 2) F] in
/-- (C1) A nonzero coefficient vector vanishes at no more than `k - 1` distinct points. -/
theorem card_roots_le {p : Fin k → F} (hp : p ≠ 0) {t : Fin m → F} (ht : Function.Injective t) :
    (Finset.univ.filter fun j => evalPoly p (t j) = 0).card ≤ k - 1 := by
  set Z := (Finset.univ.filter fun j => evalPoly p (t j) = 0)
  rw [← Finset.card_image_of_injective Z ht]
  refine (Polynomial.card_le_degree_of_subset_roots ?_).trans (natDegree_toPoly_le p)
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
  rw [Polynomial.mem_roots (toPoly_ne_zero hp), Polynomial.IsRoot, eval_toPoly]
  exact (Finset.mem_filter.mp hj).2

/-! ### Trace counting -/

omit [DecidableEq F] in
/-- All fibres of a surjective `𝔽₂`-linear map out of `F` have size `|F| / |V|`. -/
theorem card_fiber_mul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] (f : F →ₗ[ZMod 2] V) (hf : Function.Surjective f) (v : V) :
    (Finset.univ.filter fun β : F => f β = v).card * Fintype.card V = Fintype.card F := by
  classical
  have fib : ∀ w : V, (Finset.univ.filter fun β : F => f β = w).card =
      (Finset.univ.filter fun β : F => f β = 0).card := by
    intro w
    obtain ⟨x, hx⟩ := hf w
    refine Finset.card_bij (fun β _ => β - x) ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      simp [map_sub, hβ, hx]
    · intro a _ b _ h; simpa using h
    · intro β hβ
      refine ⟨β + x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      simp [map_add, hβ, hx]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset F))
    (t := (Finset.univ : Finset V)) (f := f) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl (fun w _ => ?_), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    fib v, mul_comm]
  exact fib w

/-- `β ↦ Tr(β y)` as an `𝔽₂`-linear map. -/
noncomputable def trMul (y : F) : F →ₗ[ZMod 2] ZMod 2 :=
  tr ∘ₗ LinearMap.mulRight (ZMod 2) y

omit [Fintype F] [DecidableEq F] in
@[simp] theorem trMul_apply (y β : F) : trMul y β = tr (β * y) := rfl

omit [DecidableEq F] in
theorem trMul_surjective {y : F} (hy : y ≠ 0) : Function.Surjective (trMul y) := by
  intro e
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F e
  exact ⟨x * y⁻¹, by simp [inv_mul_cancel_right₀ hy, hx]⟩

omit [DecidableEq F] in
/-- (C2) For `y ≠ 0`, `Tr(β y)` is a balanced bit. -/
theorem trace_balanced {y : F} (hy : y ≠ 0) :
    (Finset.univ.filter fun β : F => tr (β * y) = 1).card * 2 = Fintype.card F := by
  have := card_fiber_mul (trMul y) (trMul_surjective hy) 1
  convert this using 2
  · congr 1
  · rfl

omit [DecidableEq F] in
theorem exists_pattern_one_zero {y₁ y₂ : F} (h₁ : y₁ ≠ 0) (h₁₂ : y₁ ≠ y₂) :
    ∃ β : F, tr (β * y₁) = 1 ∧ tr (β * y₂) = 0 := by
  obtain ⟨β₀, h₀⟩ := trMul_surjective h₁ 1
  obtain ⟨β₁, hd⟩ := trMul_surjective (sub_ne_zero.mpr h₁₂) 1
  simp only [trMul_apply, mul_sub, map_sub] at h₀ hd
  have key : ∀ b c d : ZMod 2, c - d = 1 →
      (b = 0) ∨ (c = 1 ∧ d = 0) ∨ (1 + c = 1 ∧ b + d = 0) := by decide
  rcases key (tr (β₀ * y₂)) (tr (β₁ * y₁)) (tr (β₁ * y₂)) hd with h | h | h
  · exact ⟨β₀, h₀, h⟩
  · exact ⟨β₁, h⟩
  · exact ⟨β₀ + β₁, by simpa [add_mul, h₀] using h⟩

omit [DecidableEq F] in
/-- (C3) For distinct nonzero `y₁, y₂`, the pair `(Tr(β y₁), Tr(β y₂))` is uniform. -/
theorem trace_pair {y₁ y₂ : F} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₁₂ : y₁ ≠ y₂) (e₁ e₂ : ZMod 2) :
    (Finset.univ.filter fun β : F => tr (β * y₁) = e₁ ∧ tr (β * y₂) = e₂).card * 4 =
      Fintype.card F := by
  let L := (trMul y₁).prod (trMul y₂)
  have hL : Function.Surjective L := by
    obtain ⟨a, ha₁, ha₂⟩ := exists_pattern_one_zero h₁ h₁₂
    obtain ⟨b, hb₂, hb₁⟩ := exists_pattern_one_zero h₂ (Ne.symm h₁₂)
    rintro ⟨f₁, f₂⟩
    refine ⟨f₁ • a + f₂ • b, ?_⟩
    simp only [L, LinearMap.prod_apply, Function.prod, map_add, map_smul]
    simp [ha₁, ha₂, hb₁, hb₂]
  have := card_fiber_mul L hL (e₁, e₂)
  convert this using 2
  · congr 1
  · rfl

/-- (C4) If `y₂ ≠ 0` and `y₁ ≠ y₂`, the pattern `(0, 1)` has probability at least `1/4`. -/
theorem pattern_lower {y₁ y₂ : F} (h₂ : y₂ ≠ 0) (h₁₂ : y₁ ≠ y₂) :
    Fintype.card F ≤
      4 * (Finset.univ.filter fun β : F => tr (nz β * y₁) = 0 ∧ tr (nz β * y₂) = 1).card := by
  have sub : (Finset.univ.filter fun β : F => tr (β * y₁) = 0 ∧ tr (β * y₂) = 1) ⊆
      (Finset.univ.filter fun β : F => tr (nz β * y₁) = 0 ∧ tr (nz β * y₂) = 1) := by
    intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    have : β ≠ 0 := by rintro rfl; simp at hβ
    rwa [nz_of_ne_zero this]
  by_cases h₁ : y₁ = 0
  · subst h₁
    have h := trace_balanced h₂
    have sub' : (Finset.univ.filter fun β : F => tr (β * y₂) = 1) ⊆
        (Finset.univ.filter fun β : F => tr (nz β * 0) = 0 ∧ tr (nz β * y₂) = 1) := by
      refine subset_trans ?_ sub
      intro β hβ; simpa using hβ
    have := Finset.card_le_card sub'
    omega
  · have h := trace_pair h₁ h₂ h₁₂ 0 1
    have := Finset.card_le_card sub
    omega

/-! ### Good positions -/

omit [Fintype F] [Algebra (ZMod 2) F] in
/-- (C5) For `q ≠ 0` and `p ≠ q`, all but `2 (k - 1)` points are good. -/
theorem good_positions {p q : Fin k → F} (hq : q ≠ 0) (hpq : p ≠ q) {t : Fin m → F}
    (ht : Function.Injective t) :
    m ≤ (Finset.univ.filter fun j => evalPoly q (t j) ≠ 0 ∧
        evalPoly p (t j) ≠ evalPoly q (t j)).card + 2 * (k - 1) := by
  have h1 := card_roots_le hq ht
  have h2 := card_roots_le (sub_ne_zero.mpr hpq) ht
  have cover : (Finset.univ : Finset (Fin m)) ⊆
      (Finset.univ.filter fun j => evalPoly q (t j) ≠ 0 ∧
        evalPoly p (t j) ≠ evalPoly q (t j)) ∪
      (Finset.univ.filter fun j => evalPoly q (t j) = 0) ∪
      (Finset.univ.filter fun j => evalPoly (p - q) (t j) = 0) := by
    intro j _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, evalPoly_sub,
      sub_eq_zero]
    tauto
  have := (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- (C6) At a good point the check-bit pair is `(0, 1)` with probability at least `1/4`. -/
theorem pattern_at_good {p q : Fin k → F} {t : F} (hq : evalPoly q t ≠ 0)
    (hpq : evalPoly p t ≠ evalPoly q t) :
    Fintype.card F ≤
      4 * (Finset.univ.filter fun β : F => checkBit β t p = 0 ∧ checkBit β t q = 1).card :=
  pattern_lower hq hpq

/-! ### Independent coordinates -/

/-- (C7) If each coordinate `j ∈ good` lands outside `S j` with probability at most `c / d`,
then all coordinates in `good` avoid `S` with probability at most `(c / d) ^ |good|`. -/
theorem card_pi_avoid_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ j, Fintype (Ω j)] (good : Finset ι) (S : ∀ j, Ω j → Prop) [∀ j, DecidablePred (S j)]
    {c d : ℕ}
    (hS : ∀ j ∈ good, d * (Finset.univ.filter fun ω => ¬ S j ω).card ≤ c * Fintype.card (Ω j)) :
    (Finset.univ.filter fun ω : ∀ j, Ω j => ∀ j ∈ good, ¬ S j (ω j)).card * d ^ good.card ≤
      c ^ good.card * ∏ j, Fintype.card (Ω j) := by
  classical
  let A : ∀ j, Finset (Ω j) := fun j =>
    if j ∈ good then Finset.univ.filter fun ω => ¬ S j ω else Finset.univ
  have hA : (Finset.univ.filter fun ω : ∀ j, Ω j => ∀ j ∈ good, ¬ S j (ω j)) =
      Fintype.piFinset A := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    refine ⟨fun h j => ?_, fun h j hj => ?_⟩
    · split_ifs with hj
      · simpa using h j hj
      · simp
    · simpa [hj] using h j
  have pow_eq : ∀ a : ℕ, a ^ good.card = ∏ j, if j ∈ good then a else 1 := by
    intro a
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hA, Fintype.card_piFinset, pow_eq, pow_eq, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  by_cases hj : j ∈ good
  · simpa [A, hj, mul_comm] using hS j hj
  · simp [A, hj]

end QromOT.BatchOT.CheckCode

