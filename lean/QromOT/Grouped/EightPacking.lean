import QromOT.Grouped.EightPhysical

/-! # Packing the small competing BCH supports, also with fixed positions -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

theorem supports_separated {A B D : Finset Pos} (hA : A ∈ codeSupports)
    (hB : B ∈ codeSupports) (hs : D ⊆ A) (ht : D ⊆ B) (h : A ≠ B) :
    9 ≤ (A.card - D.card) + (B.card - D.card) := by
  obtain ⟨a,rfl⟩ := (mem_filter.mp hA).2
  obtain ⟨b,rfl⟩ := (mem_filter.mp hB).2
  have hd := separated a b (fun e => h (congrArg _ (congrArg word e)))
  let X := diff (word 0) (word a)
  let Y := diff (word 0) (word b)
  have sub : diff (word a) (word b) ⊆ (X \ D) ∪ (Y \ D) := by
    intro i hi
    have step : i ∈ D → i ∈ X ∧ i ∈ Y := fun hi => ⟨hs hi,ht hi⟩
    simp only [X,Y,diff,mem_filter,mem_univ,true_and,mem_union,mem_sdiff] at step hi ⊢
    cases ha : word a i <;> cases hb : word b i <;> cases hz : word 0 i <;>
      grind
  rw [← card_sdiff_of_subset hs,← card_sdiff_of_subset ht]
  exact hd.trans ((card_le_card sub).trans (card_union_le _ _))

def fixedSupports (F : Finset Pos) (j : ℕ) :=
  codeSupports.filter fun A => F ⊆ A ∧ A.card = j

/-- Every subpattern formed by deleting at most four unfixed positions
identifies the support. Division here is integer division. -/
theorem packing (F : Finset Pos) (j u : ℕ) (hu : u ≤ 4) (hj : F.card + u ≤ j) :
    (fixedSupports F j).card ≤
      (308-F.card).choose (j-F.card-u) / (j-F.card).choose u := by
  let C := fixedSupports F j
  let parts (A : Finset Pos) := (A \ F).powersetCard (j-F.card-u)
  have desc {A : Finset Pos} (a : A ∈ C) : A ∈ codeSupports ∧ F ⊆ A ∧ A.card = j :=
    mem_filter.mp a
  have disj : (C : Set (Finset Pos)).PairwiseDisjoint parts := by
    intro A a B b ne
    refine disjoint_left.mpr fun X xa xb => ?_
    obtain ⟨xa,hx⟩ := mem_powersetCard.mp xa
    have xb := (mem_powersetCard.mp xb).1
    have hFX : Disjoint F X := disjoint_left.mpr fun i hi h => (mem_sdiff.mp (xa h)).2 hi
    have hm := supports_separated (D := F ∪ X) (desc a).1 (desc b).1
      (union_subset (desc a).2.1 (xa.trans sdiff_subset))
      (union_subset (desc b).2.1 (xb.trans sdiff_subset)) ne
    rw [card_union_of_disjoint hFX,hx,(desc a).2.2,(desc b).2.2] at hm
    omega
  have sub : C.biUnion parts ⊆ (univ \ F).powersetCard (j-F.card-u) := by
    apply biUnion_subset.mpr
    intro A _ X ha
    unfold parts at ha
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨hs.trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl F)),he⟩
  have hc (A : Finset Pos) (a : A ∈ C) : (parts A).card = (j-F.card).choose u := by
    unfold parts
    rw [card_powersetCard,card_sdiff_of_subset (desc a).2.1,(desc a).2.2,
      Nat.choose_symm (by omega : u ≤ j-F.card)]
  have hh := card_le_card sub
  rw [card_biUnion disj, sum_congr rfl hc, sum_const, smul_eq_mul, card_powersetCard,
    card_sdiff_of_subset (subset_univ _),card_univ,show Fintype.card Pos = 308 from Fintype.card_fin _] at hh
  exact (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).mpr hh

end QromOT.BatchOT.Grouped.Eight.BCH
