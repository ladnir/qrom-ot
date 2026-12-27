import QromOT.Grouped.EightEdges

/-! # Incidences of positions with the undirected lag graphs -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback
open scoped Classical
variable {J : Finset Pos} {d e : Lag} {i k : J}

def adjacent (d : Lag) (i k : J) : Prop :=
  (i,k) ∈ edges J d ∨ (k,i) ∈ edges J d

def incident (i : J) : Finset Lag :=
  univ.filter fun d => ∃ k : J, adjacent d i k

theorem forward_diff (h : (i,k) ∈ edges J d) : atPos k - atPos i = d.val := by
  rw [← mem_edges.mp h,add_sub_cancel_left]

theorem reverse_diff (h : (k,i) ∈ edges J d) : atPos k - atPos i = -d.val := by
  rw [← neg_sub,forward_diff h]

theorem opposite (h : (i,k) ∈ edges J d) (g : (k,i) ∈ edges J e) : False := by
  have H := congrArg Fin.val ((forward_diff h).symm.trans (reverse_diff g))
  rw [axis_neg] at H
  have := d.property
  have := e.property
  omega

theorem lag_unique (h : adjacent d i k) (g : adjacent e i k) : d = e := by
  rcases h with h|h <;> rcases g with g|g
  · exact Subtype.ext ((forward_diff h).symm.trans (forward_diff g))
  · exact (opposite h g).elim
  · exact (opposite h g).elim
  · exact Subtype.ext ((forward_diff h).symm.trans (forward_diff g))

theorem incident_card (i : J) : (incident i).card ≤ J.card-1 := by
  have h (d : ↥(incident i)) : ∃ k : J, adjacent d.val i k := (mem_filter.mp d.property).2
  choose n hn using h
  have hi : Function.Injective n := by
    intro d e hde
    apply Subtype.ext
    exact lag_unique (hn d) (hde.symm ▸ hn e)
  have hn' (d) : n d ≠ i := by
    intro he
    have ht := hn d
    rw [he] at ht
    rcases ht with t|t <;> exact opposite t t
  have k := card_le_card_of_injOn n
    (t:=(univ : Finset J).erase i) (s:=univ)
    (fun d _ => mem_erase.mpr ⟨hn' d, mem_univ _⟩) hi.injOn
  simpa using k

theorem incident_on (h : (i,k) ∈ edges J d) : d ∈ incident i ∧ d ∈ incident k :=
  ⟨mem_filter.mpr ⟨mem_univ _,k,Or.inl h⟩,mem_filter.mpr ⟨mem_univ _,i,Or.inr h⟩⟩

theorem edges_total (J : Finset Pos) :
    2 * ∑ d, (edges J d).card ≤ J.card * (J.card-1) := by
  let F := fun u : Bool × (Σ d, ↥(edges J d)) =>
    if u.1 then u.2.2.val else u.2.2.val.swap
  have hi : Function.Injective F := by
    rintro ⟨b,d,p,h⟩ ⟨c,e,r,g⟩ eq
    cases b <;> cases c <;> simp only [F,ite_true,Bool.false_eq_true,ite_false] at eq
    · obtain rfl := Prod.swap_injective eq
      obtain rfl := lag_unique (d:=d) (e:=e) (i:=p.1) (k:=p.2) (Or.inl h) (Or.inl g)
      rfl
    · subst r; exact (opposite h g).elim
    · subst p; exact (opposite g h).elim
    · subst r
      obtain rfl := lag_unique (d:=d) (e:=e) (i:=p.1) (k:=p.2) (Or.inl h) (Or.inl g)
      rfl
  have hm : ∀ u, F u ∈ (univ : Finset J).offDiag := by
    rintro ⟨b,d,⟨⟨i,k⟩,h⟩⟩
    have ne : i ≠ k := by rintro rfl; exact opposite h h
    cases b <;> simp [F,ne,Ne.symm ne]
  have H := card_le_card_of_injOn F (s:=univ) (fun i _ => hm i) hi.injOn
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,offDiag_card] at H
  simpa [Nat.mul_sub] using H

theorem edge_count {J : Finset Pos} (d : Lag) :
    (edges J d).card ≤ J.card-1 := by
  let E := edges J d
  rcases E.eq_empty_or_nonempty with e|he
  · change E.card ≤ _
    simp [e]
  obtain ⟨p,hp,hk⟩ := sink E he (Subset.refl _)
  have H := card_le_card_of_injOn Prod.fst (s:=E) (t:=(univ : Finset J).erase p.2)
    (fun i hi => mem_erase.mpr ⟨hk i hi,mem_univ _⟩) (fun _ h _ g => fst_unique h g)
  simpa [E] using H

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
