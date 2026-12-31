module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-!
# The output map of the batch OT and its rank under a corrupt sender

The receiver samples `α β : E` and forms the binary matrix `B = [I_n | U]` with `n` rows and
`n + s` columns, where `Uᵀ w = P (α * w₀ + β * w₁)` for the two blocks `(w₀, w₁) = blk w`
and a surjective projection `P : E → 𝔽₂ˢ`.

A corrupt sender fixes, before `α β` are drawn, an affine set `x0 + K` of raw choices that pass
its checks. The main result `rank_loss` bounds the number of triples (raw choice, `α`, `β`)
for which the raw choice passes and `B` restricted to `K` is not surjective: the joint
probability is at most `2⁻ᵈ (2ᵈ - 1) 2⁻ˢ` where `d = n + s - dim K`.
-/

@[expose] public section

namespace QromOT.BatchOT.OutputMap

open Module Function Finset

/-! ### Generic counting lemmas -/

/-- A surjective additive map between finite groups has fibers of size `|V| / |W|`. -/
theorem card_fiber_mul {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq W] (L : V →+ W) (hL : Surjective L) (y : W) :
    (univ.filter fun v => L v = y).card * Fintype.card W = Fintype.card V := by
  have key : ∀ y, (univ.filter fun v => L v = y).card = (univ.filter fun v => L v = 0).card := by
    intro y
    obtain ⟨v0, hv0⟩ := hL y
    refine Finset.card_nbij' (fun v => v - v0) (fun v => v + v0) ?_ ?_ ?_ ?_ <;>
      intro v hv <;> simp_all
  have h := Finset.card_eq_sum_card_fiberwise (f := L) (s := (univ : Finset V))
    (t := (univ : Finset W)) (fun _ _ => Finset.mem_coe.2 (mem_univ _))
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl fun b _ => key b, key y, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- The number of vectors in a subspace of `𝔽₂^ι` is `2 ^ dim`. -/
theorem card_filter_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ K)] :
    (univ.filter (· ∈ K)).card = 2 ^ finrank (ZMod 2) K := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- The orthogonal complement of `K` under the dot product. -/
def perp {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (K : Submodule F (ι → F)) : Submodule F (ι → F) :=
  K.dualAnnihilator.comap (dotProductEquiv F ι : (ι → F) →ₗ[F] Module.Dual F (ι → F))

theorem mem_perp {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (K : Submodule F (ι → F)) (c : ι → F) : c ∈ perp K ↔ ∀ x ∈ K, c ⬝ᵥ x = 0 := by
  simp [perp, Submodule.mem_dualAnnihilator]

theorem finrank_add_finrank_perp {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (K : Submodule F (ι → F)) :
    finrank F K + finrank F (perp K) = Fintype.card ι := by
  rw [perp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fintype_fun_eq_card]

/-- A proper subspace of `F^ι` is annihilated by a nonzero vector. -/
theorem exists_ne_zero_dot_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (W : Submodule F (ι → F)) (hW : W ≠ ⊤) : ∃ w : ι → F, w ≠ 0 ∧ ∀ y ∈ W, w ⬝ᵥ y = 0 := by
  obtain ⟨f, hf0, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hW)
  refine ⟨(dotProductEquiv F ι).symm f, ?_, fun y hy => ?_⟩
  · intro h
    apply hf0
    rw [← (dotProductEquiv F ι).apply_symm_apply f, h, map_zero]
  · calc (dotProductEquiv F ι).symm f ⬝ᵥ y
        = dotProductEquiv F ι ((dotProductEquiv F ι).symm f) y := rfl
      _ = f y := by rw [LinearEquiv.apply_symm_apply]
      _ = 0 := hle hy

/-! ### The output map -/

variable {E : Type*} [Field E] [Algebra (ZMod 2) E] {n s : ℕ}
  (blk : (Fin n → ZMod 2) →ₗ[ZMod 2] E × E) (P : E →ₗ[ZMod 2] (Fin s → ZMod 2))

/-- The transpose of `U`: `w ↦ P (α * w₀ + β * w₁)` where `(w₀, w₁) = blk w`. -/
def Ut (α β : E) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun w := P (α * (blk w).1 + β * (blk w).2)
  map_add' w w' := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, mul_add]
    abel
  map_smul' c w := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_add,
      RingHom.id_apply]

@[simp] theorem Ut_apply (α β : E) (w : Fin n → ZMod 2) :
    Ut blk P α β w = P (α * (blk w).1 + β * (blk w).2) := rfl

/-- The transpose of `B = [I_n | U]`: `w ↦ (w, Uᵀ w)`. -/
def Bt (α β : E) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n ⊕ Fin s → ZMod 2) where
  toFun w := Sum.elim w (Ut blk P α β w)
  map_add' w w' := by
    ext (i | k) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, map_add]
  map_smul' c w := by
    ext (i | k) <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, map_smul,
      RingHom.id_apply]

@[simp] theorem Bt_apply_inl (α β : E) (w : Fin n → ZMod 2) (i : Fin n) :
    Bt blk P α β w (Sum.inl i) = w i := rfl

@[simp] theorem Bt_apply_inr (α β : E) (w : Fin n → ZMod 2) (k : Fin s) :
    Bt blk P α β w (Sum.inr k) = Ut blk P α β w k := rfl

/-- The output matrix `B = [I_n | U]`, as a map from raw choices to outputs. -/
def B (α β : E) : (Fin n ⊕ Fin s → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x i := x (Sum.inl i) + ∑ k, Ut blk P α β (Pi.single i 1) k * x (Sum.inr k)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem B_apply (α β : E) (x : Fin n ⊕ Fin s → ZMod 2) (i : Fin n) :
    B blk P α β x i = x (Sum.inl i) + ∑ k, Ut blk P α β (Pi.single i 1) k * x (Sum.inr k) :=
  rfl

theorem Ut_eq_sum (α β : E) (w : Fin n → ZMod 2) :
    Ut blk P α β w = ∑ i, w i • Ut blk P α β (Pi.single i 1) := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : Fin n → ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul]

/-- (O1) `Bt` is the transpose of `B`. -/
theorem dot_B (α β : E) (w : Fin n → ZMod 2) (x : Fin n ⊕ Fin s → ZMod 2) :
    w ⬝ᵥ B blk P α β x = Bt blk P α β w ⬝ᵥ x := by
  rw [dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [B_apply, Bt_apply_inl, Bt_apply_inr]
  rw [Ut_eq_sum blk P α β w]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- (O2) `B` is surjective. -/
theorem B_surjective (α β : E) : Surjective (B blk P α β) := fun y =>
  ⟨Sum.elim y 0, by ext i; simp [B_apply]⟩

/-- (O3) For a fixed nonzero `w`, `Uᵀ w` is uniform on `𝔽₂ˢ` over uniform `(α, β)`. -/
theorem Ut_uniform [Fintype E] (hblk : Injective blk) (hP : Surjective P) {w : Fin n → ZMod 2}
    (hw : w ≠ 0) (y : Fin s → ZMod 2) :
    (univ.filter fun p : E × E => Ut blk P p.1 p.2 w = y).card * 2 ^ s =
      Fintype.card E ^ 2 := by
  have hab : (blk w).1 ≠ 0 ∨ (blk w).2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (hblk (by rw [map_zero]; exact Prod.ext h.1 h.2))
  let L : E × E →+ (Fin s → ZMod 2) := P.toAddMonoidHom.comp
    { toFun := fun p => p.1 * (blk w).1 + p.2 * (blk w).2
      map_zero' := by simp
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_mul]; abel }
  have hL : Surjective L := by
    intro z
    obtain ⟨e, rfl⟩ := hP z
    rcases hab with ha | hb
    · exact ⟨(e / (blk w).1, 0), by simp [L, ha]⟩
    · exact ⟨(0, e / (blk w).2), by simp [L, hb]⟩
  have h := card_fiber_mul L hL y
  have hc : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by simp
  rw [hc, Fintype.card_prod, ← sq] at h
  convert h using 4 with p
  simp [L]

/-- (O4) `B` fails to be surjective on `K` exactly when some nonzero `w` has `Bᵀ w ⊥ K`. -/
theorem not_surjective_iff (α β : E) (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) :
    ¬ Surjective ((B blk P α β).domRestrict K) ↔
      ∃ w, w ≠ 0 ∧ ∀ x ∈ K, Bt blk P α β w ⬝ᵥ x = 0 := by
  constructor
  · intro h
    have hr : K.map (B blk P α β) ≠ ⊤ := by
      rwa [← LinearMap.range_domRestrict, Ne, LinearMap.range_eq_top]
    obtain ⟨w, hw, hw'⟩ := exists_ne_zero_dot_eq_zero _ hr
    exact ⟨w, hw, fun x hx => by rw [← dot_B]; exact hw' _ (Submodule.mem_map_of_mem hx)⟩
  · rintro ⟨w, hw, hK⟩ hs
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    obtain ⟨⟨x, hx⟩, hxe⟩ := hs (Pi.single i 1)
    have h := hK x hx
    rw [← dot_B] at h
    simp only [LinearMap.domRestrict_apply] at hxe
    rw [hxe, dotProduct_single, mul_one] at h
    exact hi h

open Classical in
/-- (O5a) The affine set `x0 + K` has `2 ^ (n + s - d)` elements. -/
theorem card_passing (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) {d : ℕ}
    (hd : finrank (ZMod 2) K + d = n + s) (x0 : Fin n ⊕ Fin s → ZMod 2) :
    (univ.filter fun b : Fin n ⊕ Fin s → ZMod 2 => b - x0 ∈ K).card * 2 ^ d = 2 ^ (n + s) := by
  have h : (univ.filter fun b : Fin n ⊕ Fin s → ZMod 2 => b - x0 ∈ K).card =
      (univ.filter (· ∈ K)).card :=
    Finset.card_nbij' (fun b => b - x0) (fun b => b + x0) (fun b hb => by simp_all)
      (fun b hb => by simp_all) (fun b _ => by simp) (fun b _ => by simp)
  rw [h, card_filter_mem, ← pow_add, hd]

open Classical in
/-- (O5b) Union bound over the nonzero vectors of `K⊥`. -/
theorem card_rank_fail [Fintype E] (hblk : Injective blk) (hP : Surjective P)
    (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) {d : ℕ}
    (hd : finrank (ZMod 2) K + d = n + s) :
    (univ.filter fun p : E × E => ¬ Surjective ((B blk P p.1 p.2).domRestrict K)).card *
        2 ^ s ≤ (2 ^ d - 1) * Fintype.card E ^ 2 := by
  set C := (univ.filter (· ∈ perp K)).erase 0 with hCdef
  have hC : C.card = 2 ^ d - 1 := by
    have hp := finrank_add_finrank_perp K
    simp only [Fintype.card_sum, Fintype.card_fin] at hp
    rw [Finset.card_erase_of_mem (by simp), card_filter_mem]
    congr 2
    omega
  let A : (Fin n ⊕ Fin s → ZMod 2) → Finset (E × E) := fun c =>
    univ.filter fun p : E × E => c ∘ Sum.inl ≠ 0 ∧ Ut blk P p.1 p.2 (c ∘ Sum.inl) = c ∘ Sum.inr
  have hsub : (univ.filter fun p : E × E => ¬ Surjective ((B blk P p.1 p.2).domRestrict K)) ⊆
      C.biUnion A := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨w, hw, hK⟩ := (not_surjective_iff blk P p.1 p.2 K).1 hp
    have hl : Bt blk P p.1 p.2 w ∘ Sum.inl = w := rfl
    have hr : Bt blk P p.1 p.2 w ∘ Sum.inr = Ut blk P p.1 p.2 w := rfl
    rw [Finset.mem_biUnion]
    refine ⟨Bt blk P p.1 p.2 w, ?_, ?_⟩
    · rw [hCdef, Finset.mem_erase, mem_filter, mem_perp]
      refine ⟨fun h => hw ?_, mem_univ _, hK⟩
      rw [← hl, h]
      rfl
    · simpa [A, hl, hr] using hw
  have hA : ∀ c ∈ C, (A c).card * 2 ^ s ≤ Fintype.card E ^ 2 := by
    intro c _
    by_cases h : c ∘ Sum.inl = 0
    · simp [A, h]
    · rw [← Ut_uniform blk P hblk hP h (c ∘ Sum.inr)]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card fun p hp => by
        simp only [A, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2)
  calc _ ≤ (C.biUnion A).card * 2 ^ s := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ c ∈ C, (A c).card) * 2 ^ s := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ c ∈ C, (A c).card * 2 ^ s := Finset.sum_mul _ _ _
    _ ≤ ∑ _c ∈ C, Fintype.card E ^ 2 := Finset.sum_le_sum hA
    _ = (2 ^ d - 1) * Fintype.card E ^ 2 := by rw [Finset.sum_const, hC, smul_eq_mul]

open Classical in
/-- (O5) The main bound: the probability that a uniform raw choice passes the sender's checks
and `B` fails to be surjective on `K` is at most `2⁻ᵈ (2ᵈ - 1) 2⁻ˢ`. -/
theorem rank_loss [Fintype E] (hblk : Injective blk) (hP : Surjective P)
    (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) {d : ℕ}
    (hd : finrank (ZMod 2) K + d = n + s) (x0 : Fin n ⊕ Fin s → ZMod 2) :
    (univ.filter fun t : (Fin n ⊕ Fin s → ZMod 2) × E × E =>
        t.1 - x0 ∈ K ∧ ¬ Surjective ((B blk P t.2.1 t.2.2).domRestrict K)).card *
        2 ^ d * 2 ^ s ≤ (2 ^ d - 1) * 2 ^ (n + s) * Fintype.card E ^ 2 := by
  rw [← Finset.univ_product_univ,
    Finset.filter_product (fun b : Fin n ⊕ Fin s → ZMod 2 => b - x0 ∈ K)
      (fun p : E × E => ¬ Surjective ((B blk P p.1 p.2).domRestrict K)),
    Finset.card_product]
  calc _ = ((univ.filter fun b : Fin n ⊕ Fin s → ZMod 2 => b - x0 ∈ K).card * 2 ^ d) *
        ((univ.filter fun p : E × E => ¬ Surjective ((B blk P p.1 p.2).domRestrict K)).card *
          2 ^ s) := by ring
    _ ≤ 2 ^ (n + s) * ((2 ^ d - 1) * Fintype.card E ^ 2) := by
      rw [card_passing K hd x0]
      exact Nat.mul_le_mul_left _ (card_rank_fail blk P hblk hP K hd)
    _ = _ := by ring

end QromOT.BatchOT.OutputMap
