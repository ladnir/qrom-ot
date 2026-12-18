import QromOT.Grouped.DualRank

/-! # Short-seed output maps

For the systematic map, it suffices that every nonzero input to the
transpose of the random block produces a uniform word. The entries of the
block need not be independent.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.ShortMatrix
open FS.Growing.Matrix Function Module Finset OutputMap
open scoped Classical
set_option maxHeartbeats 650000

variable {n s : ℕ} {U : Type} [Fintype U] (m : U → Seed n s)

def Uniform : Prop := ∀ w : Bits n, w ≠ 0 → ∀ y : Bits s,
    (univ.filter fun u => Ut (m u) w = y).card * 2^s = Fintype.card U

/-- Count seeds at which a nonzero output parity vanishes on K.
The first n bits of a dual vector determine the output parity. -/
theorem rank (h : Uniform m)
    (K : Submodule (ZMod 2) (Raw n s)) {d : ℕ} (hd : finrank (ZMod 2) K + d = n+s) :
    (univ.filter fun u => ¬ Surjective ((FS.Growing.Matrix.B (m u)).domRestrict K)).card *
      2^s ≤ (2^d-1) * Fintype.card U := by
  let C := (univ.filter (· ∈ perp K)).erase 0
  have hC : C.card = 2 ^ d - 1 := by
    have hp := finrank_add_finrank_perp K
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hp
    have hh := Nat.add_left_cancel (hp.trans hd.symm)
    unfold C
    rw [card_erase_of_mem (by simp),card_filter_mem,hh]
  let A := fun v : Raw n s => univ.filter fun u =>
    v ∘ Sum.inl ≠ 0 ∧ Ut (m u) (v ∘ Sum.inl) = v ∘ Sum.inr
  have hA (v) : (A v).card * 2^s ≤ Fintype.card U := by
    by_cases hv : v ∘ Sum.inl = 0
    · simp [A,hv]
    · simp [A,hv,h _ hv]
  have hsub : (univ.filter fun u => ¬ Surjective ((FS.Growing.Matrix.B (m u)).domRestrict K))
      ⊆ C.biUnion A := by
    intro u hu
    obtain ⟨w,hw,hK⟩ := (FS.Growing.Matrix.not_surjective_iff (m u) K).mp (mem_filter.mp hu).2
    refine mem_biUnion.mpr ⟨FS.Growing.Matrix.Bt (m u) w,?_,mem_filter.mpr ⟨mem_univ _,hw,rfl⟩⟩
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _, (mem_perp ..).mpr hK⟩⟩
    intro he
    exact hw (congrArg (fun z : Raw n s => z ∘ Sum.inl) he)
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul,← hC]
  exact (sum_le_sum (fun v _ => hA v)).trans (by simp)

def family (h : Uniform m) : OutputFamily n s U where
  map u := FS.Growing.Matrix.B (m u)
  onto u := B_surjective _
  rank K {d} hd x := by
    rw [← univ_product_univ, filter_product (fun b : Raw n s => b - x ∈ K)
        (fun u => ¬ Surjective ((FS.Growing.Matrix.B (m u)).domRestrict K)),card_product]
    have hh := Nat.mul_le_mul_left (2^(n+s)) (rank m h K hd)
    calc
      _ = ((univ.filter fun b : Raw n s => b - x ∈ K).card * 2^d) *
          ((univ.filter fun u => ¬ Surjective ((FS.Growing.Matrix.B (m u)).domRestrict K)).card * 2^s) := by ring
      _ ≤ _ := by rw [card_passing K hd x]; exact hh.trans (le_of_eq (by ring))

end QromOT.BatchOT.Grouped.ShortMatrix
