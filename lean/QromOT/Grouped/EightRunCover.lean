import QromOT.Grouped.EightForced

/-! # Covering supports with a high-multiplicity lag -/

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

def cover (j : ℕ) (p : Bool) (s : ℕ) :=
  (Icc 1 (min s (j-s))).biUnion fun h =>
    univ.biUnion fun d : Lag =>
      ((available d).powersetCard h).biUnion fun H =>
        (H.finsuppAntidiag (s-h)).biUnion fun n =>
          clipped j p (s+h) (vertices d (unfoldRuns d H n))

def coverCap (j : ℕ) (p : Bool) (s : ℕ) :=
  ∑ h ∈ Icc 1 (min s (j-s)),
    endCap h * (s-1).choose (h-1) * packingCap j p (s+h)

theorem cover_bound (j : ℕ) (p : Bool) (s : ℕ) :
    (cover j p s).card ≤ coverCap j p s := by
  refine card_biUnion_le.trans (sum_le_sum fun h hh => ?_)
  rw [mem_Icc] at hh
  refine card_biUnion_le.trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (endCap_bound h)))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun d _ => card_biUnion_le.trans ?_
  rw [← card_powersetCard h (available d),mul_assoc,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun H hH => card_biUnion_le.trans ?_
  have eq : (H.finsuppAntidiag (s-h)).card = (s-1).choose (h-1) := by
    rw [card_finsuppAntidiag_nat_eq_choose,(mem_powersetCard.mp hH).2,
      show h + (s-h) - 1 = s - 1 by omega,
      show s-h = s-1-(h-1) by omega,Nat.choose_symm (by omega)]
  rw [← eq,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun n _ => clipped_bound _ _ _ _ (by omega)

theorem cover_mem {J : Finset Pos} {j : ℕ} {p : Bool} {s : ℕ}
    (hj : J ∈ family j p ∅) (hs : 0 < s) (d : Lag) (h : s ≤ (edges J d).card) :
    J ∈ cover j p s := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq h
  let E := T.image (fun e => atPos e.1)
  have he : E.card = s := by
    rw [← hc]
    exact card_image_of_injOn fun _ hp _ hg e => fst_unique (hT hp) (hT hg) (atPos_inj e)
  have H (i : Axis) (hi : i ∈ E) : i ∈ J.image place ∧ i+d.val ∈ J.image place := by
    obtain ⟨e,g,rfl⟩ := mem_image.mp hi
    rw [mem_edges.mp (hT g)]
    exact ⟨mem_image.mpr ⟨_,e.1.property,rfl⟩,mem_image.mpr ⟨_,e.2.property,rfl⟩⟩
  have V : vertices d E ⊆ J.image place := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (H _ h).1
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact (H _ hk).2
  have low (i : Axis) (hi : i ∈ J.image place) : i.val < 308 := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact k.isLt
  have hl : ∀ i ∈ E, i.val < 308 := fun _ g => low _ (H _ g).1
  obtain ⟨n,hn⟩ := encode d E hl
  let F := ends d E
  have ha : F ⊆ available d := by
    intro i hi
    have hh := H i (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨mem_univ _,low i hh.1,low _ hh.2⟩
  have hk : F.Nonempty := by
    obtain ⟨i,g,l⟩ := not_closed d E (card_pos.mp (by omega)) hl
    exact ⟨i,mem_filter.mpr ⟨g,l⟩⟩
  have ht : F.card ≤ s := he ▸ card_le_card (show F ⊆ E from filter_subset ..)
  have hv : (force (vertices d E)).card = s + F.card := by
    rw [(force_ok V).2,end_card,he]
  have hh := (family_mem.mp hj).2
  have hw := card_le_card (force_ok V).1
  have hn' := card_pos.mpr hk
  refine mem_biUnion.mpr ⟨F.card,mem_Icc.mpr (by omega),mem_biUnion.mpr ⟨d,
    mem_univ _,mem_biUnion.mpr ⟨F,mem_powersetCard.mpr ⟨ha,rfl⟩,?_⟩⟩⟩
  let z : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm n
  have eq : ⇑z = n := Finsupp.equivFunOnFinite.apply_symm_apply n
  refine mem_biUnion.mpr ⟨z,mem_finsuppAntidiag.mpr ⟨?_,?_⟩,?_⟩
  · rw [eq,← he,← hn.2.2]
    exact (Nat.add_sub_cancel _ _).symm
  · intro i hi
    by_contra hnF
    exact (Finsupp.mem_support_iff.mp hi) (by rw [eq]; exact hn.1 _ hnF)
  · rw [eq,show unfoldRuns d F n = E from hn.2.1.symm,clipped,ite_eq_left hv]
    exact family_mem.mpr ⟨(force_ok V).1,hh⟩

end Runs

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
