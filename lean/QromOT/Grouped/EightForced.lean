import QromOT.Grouped.EightRunCount

/-! # Supports with a prescribed set of positions -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback
namespace Runs

def family (j : ℕ) (p : Bool) (F : Finset Pos) : Finset (Finset Pos) :=
  if p then fixedSupports F j else (univ.powersetCard j).filter fun J => F ⊆ J

theorem family_mem {J F : Finset Pos} {j : ℕ} {p : Bool} :
    J ∈ family j p F ↔ F ⊆ J ∧ J.card = j ∧ (p = true → J ∈ codeSupports) := by
  cases p
  · change J ∈ (univ.powersetCard j).filter (fun K => F ⊆ K) ↔ _
    rw [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2,by simp⟩,fun h => ⟨⟨subset_univ _,h.2.1⟩,h.1⟩⟩
  · change J ∈ fixedSupports F j ↔ _
    rw [fixedSupports,mem_filter]
    exact ⟨fun h => ⟨h.2.1,h.2.2,fun _ => h.1⟩,fun h => ⟨h.2.2 rfl,h.1,h.2.1⟩⟩

def packingCap (j : ℕ) (p : Bool) (k : ℕ) : ℕ :=
  let u := if p then min 4 (j-k) else 0
  (308-k).choose (j-k-u) / (j-k).choose u

theorem family_bound {j : ℕ} {F : Finset Pos} (p : Bool) (hk : F.card ≤ j) :
    (family j p F).card ≤ packingCap j p F.card := by
  cases p
  · let f := fun J : Finset Pos => J \ F
    have t : (family j false F).card ≤ ((univ \ F).powersetCard (j-F.card)).card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro J hJ
        obtain ⟨h,g,_⟩ := family_mem.mp hJ
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl F),
          by rw [card_sdiff_of_subset h,g]⟩
      · intro J hJ K hK e
        obtain ⟨a,_⟩ := family_mem.mp hJ
        obtain ⟨b,_⟩ := family_mem.mp hK
        rw [← sdiff_union_of_subset a,← sdiff_union_of_subset b]
        exact congrArg (· ∪ F) e
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ] at t
    simpa [packingCap,Pos] using t
  · exact packing F j (min 4 (j-F.card)) (min_le_left ..) (by omega)

def force (V : Finset Axis) := univ.filter fun i : Pos => place i ∈ V

theorem force_ok {V : Finset Axis} {J : Finset Pos} (h : V ⊆ J.image place) :
    force V ⊆ J ∧ (force V).card = V.card := by
  have H : (force V).image place = V := by
    ext i
    constructor
    · intro g
      obtain ⟨j,hj,rfl⟩ := mem_image.mp g
      exact (mem_filter.mp hj).2
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp (h hi)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  rw [← H] at h
  refine ⟨?_, (card_image_of_injective (force V) place_inj).symm.trans (congrArg Finset.card H)⟩
  intro i hi
  obtain ⟨j,hj,eq⟩ := mem_image.mp (h (mem_image_of_mem place hi))
  exact place_inj eq ▸ hj

def clipped (j : ℕ) (p : Bool) (k : ℕ) (V : Finset Axis) :=
  if (force V).card = k then family j p (force V) else ∅

theorem clipped_bound (j : ℕ) (p : Bool) (k : ℕ) (V : Finset Axis) (hk : k ≤ j) :
    (clipped j p k V).card ≤ packingCap j p k := by
  unfold clipped
  split
  · rename_i e
    rw [← e]
    exact family_bound p (by omega)
  · simp

end Runs

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
