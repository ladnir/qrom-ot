import EchoOT.BatchOT.Model.Sound

/-! # A systematic binary output matrix with independent uniform entries
The counting argument follows OutputMap.rank_loss. Here a seed is the
whole rectangular block. Its coefficients can be read by indexing a word.
-/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Matrix
open Module Function Finset OutputMap
variable {n s : ℕ}
abbrev Seed (n s : ℕ) := Fin n → Fin s → ZMod 2

def Ut (u : Seed n s) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun w := ∑ i, w i • u i
  map_add' w y := by simp [add_smul, sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum,mul_smul]

@[simp] theorem Ut_basis (u : Seed n s) (i : Fin n) :
    Ut u (Pi.single i 1) = u i := by simp [Ut,Pi.single_apply]

/-- The transpose of `B = [I_n | U]`: `w ↦ (w, Uᵀ w)`. -/
def Bt (u : Seed n s) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n ⊕ Fin s → ZMod 2) where
  toFun w := Sum.elim w (Ut u w)
  map_add' w w' := by
    ext (i | k) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, map_add]
  map_smul' c w := by
    ext (i | k) <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, map_smul,
      RingHom.id_apply]

@[simp] theorem Bt_apply_inl (u : Seed n s) (w : Fin n → ZMod 2) (i : Fin n) :
    Bt u w (Sum.inl i) = w i := rfl

@[simp] theorem Bt_apply_inr (u : Seed n s) (w : Fin n → ZMod 2) (k : Fin s) :
    Bt u w (Sum.inr k) = Ut u w k := rfl

/-- The output matrix `B = [I_n | U]`, as a map from raw choices to outputs. -/
def B (u : Seed n s) : (Fin n ⊕ Fin s → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x i := x (Sum.inl i) + ∑ k, Ut u (Pi.single i 1) k * x (Sum.inr k)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem B_apply (u : Seed n s) (x : Fin n ⊕ Fin s → ZMod 2) (i : Fin n) :
    B u x i = x (Sum.inl i) + ∑ k, Ut u (Pi.single i 1) k * x (Sum.inr k) :=
  rfl

theorem Ut_eq_sum (u : Seed n s) (w : Fin n → ZMod 2) :
    Ut u w = ∑ i, w i • Ut u (Pi.single i 1) := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : Fin n → ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul]

/-- (O1) `Bt` is the transpose of `B`. -/
theorem dot_B (u : Seed n s) (w : Fin n → ZMod 2) (x : Fin n ⊕ Fin s → ZMod 2) :
    w ⬝ᵥ B u x = Bt u w ⬝ᵥ x := by
  rw [dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [B_apply, Bt_apply_inl, Bt_apply_inr]
  rw [Ut_eq_sum u w]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- (O2) `B` is surjective. -/
theorem B_surjective (u : Seed n s) : Surjective (B u) := fun y =>
  ⟨Sum.elim y 0, by ext i; simp [B_apply]⟩


/-- For nonzero w the transpose evaluation is uniform. -/
theorem Ut_uniform {w : Fin n → ZMod 2} (hw : w ≠ 0) (y : Fin s → ZMod 2) :
    (univ.filter fun p : Seed n s => Ut p w = y).card * 2 ^ s =
      Fintype.card (Seed n s) := by
  let L : Seed n s →+ (Fin s → ZMod 2) :=
    { toFun := fun u => Ut u w
      map_zero' := by simp [Ut]
      map_add' := fun u v => by simp [Ut,smul_add,Finset.sum_add_distrib] }
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hw
  have hv : w i = 1 := by
    have h : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    exact h _ hi
  have hL : Surjective L := by
    intro z
    exact ⟨Pi.single i z, by simp [L,Ut,Pi.single_apply,hv]⟩
  have hc : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by simp
  have h := card_fiber_mul L hL y
  rw [hc] at h
  exact h

/-- (O4) `B` fails to be surjective on `K` exactly when some nonzero `w` has `Bᵀ w ⊥ K`. -/
theorem not_surjective_iff (u : Seed n s) (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) :
    ¬ Surjective ((B u).domRestrict K) ↔
      ∃ w, w ≠ 0 ∧ ∀ x ∈ K, Bt u w ⬝ᵥ x = 0 := by
  constructor
  · intro h
    have hr : K.map (B u) ≠ ⊤ := by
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
/-- (O5b) Union bound over the nonzero vectors of `K⊥`. -/
theorem card_rank_fail
    (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) {d : ℕ}
    (hd : finrank (ZMod 2) K + d = n + s) :
    (univ.filter fun p : Seed n s => ¬ Surjective ((B p).domRestrict K)).card *
        2 ^ s ≤ (2 ^ d - 1) * Fintype.card (Seed n s) := by
  set C := (univ.filter (· ∈ perp K)).erase 0 with hCdef
  have hC : C.card = 2 ^ d - 1 := by
    have hp := finrank_add_finrank_perp K
    simp only [Fintype.card_sum, Fintype.card_fin] at hp
    rw [Finset.card_erase_of_mem (by simp), card_filter_mem]
    congr 2
    omega
  let A : (Fin n ⊕ Fin s → ZMod 2) → Finset (Seed n s) := fun c =>
    univ.filter fun p : Seed n s => c ∘ Sum.inl ≠ 0 ∧ Ut p (c ∘ Sum.inl) = c ∘ Sum.inr
  have hsub : (univ.filter fun p : Seed n s => ¬ Surjective ((B p).domRestrict K)) ⊆
      C.biUnion A := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨w, hw, hK⟩ := (not_surjective_iff p K).1 hp
    have hl : Bt p w ∘ Sum.inl = w := rfl
    have hr : Bt p w ∘ Sum.inr = Ut p w := rfl
    rw [Finset.mem_biUnion]
    refine ⟨Bt p w, ?_, ?_⟩
    · rw [hCdef, Finset.mem_erase, mem_filter, mem_perp]
      refine ⟨fun h => hw ?_, mem_univ _, hK⟩
      rw [← hl, h]
      rfl
    · simpa [A, hl, hr] using hw
  have hA : ∀ c ∈ C, (A c).card * 2 ^ s ≤ Fintype.card (Seed n s) := by
    intro c _
    by_cases h : c ∘ Sum.inl = 0
    · simp [A, h]
    · rw [← Ut_uniform  h (c ∘ Sum.inr)]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card fun p hp => by
        simp only [A, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2)
  calc _ ≤ (C.biUnion A).card * 2 ^ s := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ c ∈ C, (A c).card) * 2 ^ s := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ c ∈ C, (A c).card * 2 ^ s := Finset.sum_mul _ _ _
    _ ≤ ∑ _c ∈ C, Fintype.card (Seed n s) := Finset.sum_le_sum hA
    _ = (2 ^ d - 1) * Fintype.card (Seed n s) := by rw [Finset.sum_const, hC, smul_eq_mul]

open Classical in
/-- (O5) The main bound: the probability that a uniform raw choice passes the sender's checks
and `B` fails to be surjective on `K` is at most `2⁻ᵈ (2ᵈ - 1) 2⁻ˢ`. -/
theorem rank_loss
    (K : Submodule (ZMod 2) (Fin n ⊕ Fin s → ZMod 2)) {d : ℕ}
    (hd : finrank (ZMod 2) K + d = n + s) (x0 : Fin n ⊕ Fin s → ZMod 2) :
    (univ.filter fun t : (Fin n ⊕ Fin s → ZMod 2) × Seed n s =>
        t.1 - x0 ∈ K ∧ ¬ Surjective ((B t.2).domRestrict K)).card *
        2 ^ d * 2 ^ s ≤ (2 ^ d - 1) * 2 ^ (n + s) * Fintype.card (Seed n s) := by
  rw [← Finset.univ_product_univ,
    Finset.filter_product (fun b : Fin n ⊕ Fin s → ZMod 2 => b - x0 ∈ K)
      (fun p : Seed n s => ¬ Surjective ((B p).domRestrict K)),
    Finset.card_product]
  calc _ = ((univ.filter fun b : Fin n ⊕ Fin s → ZMod 2 => b - x0 ∈ K).card * 2 ^ d) *
        ((univ.filter fun p : Seed n s => ¬ Surjective ((B p).domRestrict K)).card *
          2 ^ s) := by ring
    _ ≤ 2 ^ (n + s) * ((2 ^ d - 1) * Fintype.card (Seed n s)) := by
      rw [card_passing K hd x0]
      exact Nat.mul_le_mul_left _ (card_rank_fail  K hd)
    _ = _ := by ring


def family (n s : ℕ) : OutputFamily n s (Seed n s) where
  map := B
  onto := B_surjective
  rank := rank_loss

end EchoOT.BatchOT.FS.Growing38.Matrix
