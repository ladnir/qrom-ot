module

public import QromOT.Grouped.Table
public import Mathlib.Data.List.MinMax

/-!
# Extracting a label difference from one passing choice

The extraction compares products of *input* counts. Two local candidate sets
may have overlapping slot images, but only the anchor is in both input sets.
The search looks only at coordinate differences from the anchor.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

open Finset
open scoped Classical
noncomputable section

variable {G I A L : Type*} [Fintype A] [Fintype I] [Fintype G]
  [AddCommGroup L] [Module (ZMod 2) L]

/-- Inputs in a group that are consistent with a given difference. -/
def localSet (c : A → I → L) (anchor : A) (δ : L) : Finset A :=
  univ.filter fun a => Aligned δ (c anchor) (c a)

variable {δ ε : L}

omit [Fintype I] in
theorem local_product {c : A → I → L} (hc : Function.Injective c) (anchor : A)
    (hne : δ ≠ ε) :
    (localSet c anchor δ).card * (localSet c anchor ε).card ≤
      (Fintype.card A + 1)^2 / 4 := by
  let s := localSet c anchor δ
  let t := localSet c anchor ε
  have hsub : s ∩ t ⊆ {anchor} := by
    intro a ha
    obtain ⟨hs,ht⟩ := mem_inter.mp ha
    have h := (mem_filter.mp hs).2
    have h' := (mem_filter.mp ht).2
    apply mem_singleton.mpr
    apply hc
    funext i
    apply Eq.symm
    apply eq_of_add_eq_zero_of_zmod2
    by_contra hn
    exact hne (((h i).resolve_left hn).symm.trans ((h' i).resolve_left hn))
  have h := card_union_add_card_inter s t
  have hi := card_le_card hsub
  rw [card_singleton] at hi
  have hu := card_le_univ (s ∪ t)
  have hst : s.card + t.card ≤ Fintype.card A + 1 := by omega
  change s.card * t.card ≤ _
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  refine le_trans ?_ (Nat.pow_le_pow_left hst 2)
  nlinarith [sq_nonneg ((s.card : ℤ) - t.card)]

variable (c : G → A → I → L) (anchor : G → A)

/-- Size of the product of the candidate's local input sets. -/
def score (δ : L) := ∏ i, (localSet (c i) (anchor i) δ).card

omit [Fintype I] in
theorem score_product (hc : ∀ i, Function.Injective (c i)) (hne : δ ≠ ε) :
    score c anchor δ * score c anchor ε ≤
      ((Fintype.card A + 1)^2 / 4)^Fintype.card G := by
  unfold score
  rw [← prod_mul_distrib, ← card_univ (α := G), ← prod_const]
  exact prod_le_prod fun i _ => local_product (hc i) (anchor i) hne

/-- Only |G|·|A|·|I| candidates. No search through the whole label space. -/
def candidates : Finset L :=
  univ.image fun p : G × A × I => c p.1 (anchor p.1) p.2.2 + c p.1 p.2.1 p.2.2

omit [Module (ZMod 2) L] in
theorem candidate_count :
    (candidates c anchor).card ≤ Fintype.card G * (Fintype.card A * Fintype.card I) := by
  unfold candidates
  simpa only [card_univ, Fintype.card_prod] using
    (card_image_le (s := univ) (f := fun p : G × A × I =>
      c p.1 (anchor p.1) p.2.2 + c p.1 p.2.1 p.2.2))

variable {m : ℕ} (e : G × A × I ≃ Fin m)

/-- The candidates in the order of the enumeration `e` (with repetitions). -/
def candidateList : List L :=
  List.ofFn fun t : Fin m => let p := e.symm t; c p.1 (anchor p.1) p.2.2 + c p.1 p.2.1 p.2.2

omit [Module (ZMod 2) L] in
theorem mem_candidateList : δ ∈ candidateList c anchor e ↔ δ ∈ candidates c anchor := by
  simp only [candidateList, List.mem_ofFn, candidates, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e.symm t, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨e p, by simp⟩

/-- Choose the first maximizer in the enumeration `e`, defaulting to zero
only on the empty table. -/
def extract : L :=
  ((candidateList c anchor e).argmax (score c anchor)).getD 0

omit [Module (ZMod 2) L] in
theorem score_le_extract (h : δ ∈ candidates c anchor) :
    score c anchor δ ≤ score c anchor (extract c anchor e) := by
  have hm := (mem_candidateList c anchor e).mpr h
  unfold extract
  cases he : (candidateList c anchor e).argmax (score c anchor) with
  | none => rw [List.argmax_eq_none.mp he] at hm; simp at hm
  | some v => exact List.le_of_mem_argmax hm (show v ∈ _ from he)

variable (P : Finset (G → A))

omit [Module (ZMod 2) L] [Fintype I] in
theorem card_le_score (h : ∀ b ∈ P, Aligned δ (selected c anchor) (selected c b)) :
    P.card ≤ score c anchor δ := by
  have hs : P ⊆ Fintype.piFinset (fun i => localSet (c i) (anchor i) δ) := by
    intro b hb
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _, fun j => h b hb (i,j)⟩
  simpa only [Fintype.card_piFinset, score] using card_le_card hs

theorem extract_eq (hc : ∀ i, Function.Injective (c i)) (h : δ ∈ candidates c anchor)
    (ha : ∀ b ∈ P, Aligned δ (selected c anchor) (selected c b))
    (hbig : ((Fintype.card A + 1)^2 / 4)^Fintype.card G < P.card^2) :
    extract c anchor e = δ := by
  by_contra hn
  have hp := card_le_score c anchor P ha
  apply not_le_of_gt hbig
  rw [sq]
  exact (Nat.mul_le_mul (hp.trans (score_le_extract c anchor e h)) hp).trans
    (score_product c anchor hc hn)

end
end QromOT.BatchOT.Grouped
