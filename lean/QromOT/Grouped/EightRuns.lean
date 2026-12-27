import QromOT.Grouped.EightEdges

/-! # Encoding marked lag edges as runs

Store the last edge of each run and its number of extra edges. Removing
a source either removes a run of length one or shortens an existing run. -/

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

def stepSet (d : Lag) (E : Finset Axis) := E.image (· + d.val)

def ends (d : Lag) (E : Finset Axis) := E.filter fun i => i+d.val ∉ E

def vertices (d : Lag) (E : Finset Axis) := E ∪ stepSet d E

theorem step_card (d : Lag) (E : Finset Axis) : (stepSet d E).card = E.card :=
  card_image_of_injective _ (add_left_injective _)

theorem end_card (d : Lag) (E : Finset Axis) :
    (vertices d E).card = E.card + (ends d E).card := by
  have eq : stepSet d (ends d E) = stepSet d E \ E := by
    ext i
    simp only [stepSet,ends,mem_image,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨j,⟨h,g⟩,rfl⟩; exact ⟨⟨j,h,rfl⟩,g⟩
    · rintro ⟨⟨j,h,rfl⟩,g⟩; exact ⟨j,⟨h,g⟩,rfl⟩
  have t := card_union_of_disjoint (disjoint_sdiff : Disjoint E (stepSet d E \ E))
  rw [union_sdiff_self_eq_union,← eq,step_card] at t
  exact t

theorem source (d : Lag) (E : Finset Axis) (hn : E.Nonempty) (hl : ∀ i ∈ E, i.val < 308) :
    ∃ i ∈ E, i ∉ stepSet d E := by
  by_contra! h
  have sub : E ⊆ stepSet d E := fun i hi => h i hi
  have eq := eq_of_subset_of_card_le sub (step_card d E).le
  obtain ⟨i,hi,t⟩ := not_closed d E hn hl
  exact t (eq.symm ▸ (mem_image_of_mem (· + d.val) hi : i+d.val ∈ stepSet d E))

def unfoldRuns (d : Lag) (H : Finset Axis) (n : Axis → ℕ) :=
  H.biUnion fun j => (range (n j+1)).image fun k => j - k • d.val

theorem unfold_mem {d : Lag} {H : Finset Axis} {n : Axis → ℕ} {i : Axis} :
    i ∈ unfoldRuns d H n ↔ ∃ j ∈ H, ∃ k ≤ n j, j - k • d.val = i := by
  simp only [unfoldRuns,mem_biUnion,mem_image,mem_range,Nat.lt_succ_iff]

def Encodes (d : Lag) (E : Finset Axis) (n : Axis → ℕ) :=
  (∀ i ∉ ends d E, n i = 0) ∧ E = unfoldRuns d (ends d E) n ∧
    (∑ i ∈ ends d E, n i) + (ends d E).card = E.card

theorem shorten {d : Lag} {E : Finset Axis} {i : Axis} (h : i ∉ stepSet d E)
    (hi : i ∉ E) (h' : i+d.val ∈ E) {n : Axis → ℕ} (en : Encodes d E n) :
    ∃ m, Encodes d (insert i E) m := by
  have eq : ends d (insert i E) = ends d E := by
    ext x
    have hne (hx : x ∈ E) : x+d.val ≠ i := fun e => h (mem_image.mpr ⟨x,hx,e⟩)
    by_cases e : x = i
    · simp [ends,e,h',hi]
    · by_cases hx : x ∈ E
      · simp [ends,e,hx,hne hx]
      · simp [ends,e,hx]
  obtain ⟨j,hj,k,hk,e⟩ := unfold_mem.mp (en.2.1 ▸ h' : i+d.val ∈ unfoldRuns d (ends d E) n)
  have rel : j - (k+1) • d.val = i := by rw [add_smul,one_smul,← sub_sub,e,add_sub_cancel_right]
  have kn : k = n j := by
    by_contra ne
    apply hi
    rw [en.2.1]
    exact unfold_mem.mpr ⟨j,hj,k+1,by omega,rel⟩
  subst k
  let m := fun x => n x + if j = x then 1 else 0
  refine ⟨m,?_⟩
  rw [Encodes,eq,card_insert_of_notMem hi]
  refine ⟨fun x hx => ?_,?_,?_⟩
  · have ne : j ≠ x := by rintro rfl; contradiction
    simp [m,ne,en.1 _ hx]
  · ext y
    rw [mem_insert,unfold_mem]
    constructor
    · rintro (rfl|hy)
      · exact ⟨j,hj,n j+1,by simp [m],rel⟩
      · rw [en.2.1] at hy
        obtain ⟨l,hl,r,hr,eq'⟩ := unfold_mem.mp hy
        exact ⟨l,hl,r,hr.trans (Nat.le_add_right ..),eq'⟩
    · rintro ⟨l,hl,r,hr,rfl⟩
      by_cases k : r ≤ n l
      · exact Or.inr (by rw [en.2.1]; exact unfold_mem.mpr ⟨l,hl,r,k,rfl⟩)
      · unfold m at hr
        split at hr
        · subst l
          rw [show r = n j+1 by omega,rel]
          exact Or.inl rfl
        · omega
  · simp only [m,sum_add_distrib,sum_ite_eq,hj,ite_true]
    have := en.2.2
    omega


theorem encode (d : Lag) (E : Finset Axis) (hl : ∀ i ∈ E, i.val < 308) :
    ∃ n, Encodes d E n := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with he | h
    · exact ⟨fun _ => 0,by simp [Encodes,ends,unfoldRuns,he]⟩
    obtain ⟨i,hi,miss⟩ := source d E h hl
    let F := E.erase i
    have fs : F ⊂ E := erase_ssubset hi
    have ne : i ∉ F := notMem_erase _ _
    obtain ⟨n,en⟩ := ih F fs (fun j hj => hl j (fs.1 hj))
    have step : i ∉ stepSet d F := fun h => miss (image_mono (· + d.val) fs.1 h)
    have eq : insert i F = E := insert_erase hi
    rw [← eq]
    by_cases g : i+d.val ∈ F
    · exact shorten step ne g en
    have self : i+d.val ≠ i := fun e => miss (mem_image.mpr ⟨i,hi,e⟩)
    have H : ends d (insert i F) = insert i (ends d F) := by
      ext x
      have hne (hx : x ∈ F) : x+d.val ≠ i := fun e => step (mem_image.mpr ⟨x,hx,e⟩)
      by_cases e : x = i
      · simp [ends,e,g,self]
      · by_cases hx : x ∈ F
        · simp [ends,e,hx,hne hx]
        · simp [ends,e,hx]
    have ht : i ∉ ends d F := fun hi => ne (mem_filter.mp hi).1
    refine ⟨n,?_⟩
    rw [Encodes,H,sum_insert ht,card_insert_of_notMem ht,card_insert_of_notMem ne]
    refine ⟨fun x hx => en.1 x (fun h => hx (mem_insert_of_mem h)),?_,?_⟩
    · rw [unfoldRuns,biUnion_insert,en.1 i ht]
      change insert i F = _ ∪ unfoldRuns d (ends d F) n
      rw [← en.2.1]
      simp
    · rw [en.1 i ht,zero_add,← add_assoc,en.2.2]

end Runs

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
