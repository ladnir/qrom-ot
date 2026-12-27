module

public import QromOT.Concrete.Compact.Decoder
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Eight-way fallback decoder

Indices here are ranks in order of increasing reliability, with ties
broken by position. Work is counted on arbitrary hard words. The list
miss argument uses only the ordering and the radius-four guarantee.
-/

@[expose] public section
namespace QromOT.BatchOT.Grouped.Eight.Fallback
open Finset

abbrev Pos := Fin 308

def limit : ℕ → Pos
  | 1 => 80
  | 2 => 46
  | 3 => 30
  | 4 => 21
  | 5 => 17
  | _ => 14

def extra (j : ℕ) : Finset (Finset Pos) :=
  (Iio (limit j)).powersetCard j \ (Iio (14 : Pos)).powersetCard j

def trials : Finset (Finset Pos) :=
  (Iio (14 : Pos)).powerset ∪ (Icc (1 : ℕ) 5).biUnion extra

theorem extra_card (j : ℕ) :
    (extra j).card = (limit j).val.choose j - Nat.choose 14 j := by
  have h : (14 : Pos) ≤ limit j := by unfold limit; split <;> decide
  rw [extra, card_sdiff_of_subset (powersetCard_mono (Iio_subset_Iio h)),
    card_powersetCard, card_powersetCard, Fin.card_Iio, Fin.card_Iio]
  rfl

private theorem cap (B : Finset Pos) (E : ℕ → Finset (Finset Pos)) (hB : B.card = 14)
    (he : ∀ j, (E j).card = (limit j).val.choose j - Nat.choose 14 j) :
    (B.powerset ∪ (Icc 1 5).biUnion E).card ≤ 30260 := by
  have h : Icc (1 : ℕ) 5 = {1,2,3,4,5} := by decide
  refine (card_union_le _ _).trans ((add_le_add le_rfl (card_biUnion_le (t := E))).trans ?_)
  rw [card_powerset, hB, h]
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2,3,4,5} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3,4,5} : Finset ℕ)),
    sum_insert (by decide : (3 : ℕ) ∉ ({4,5} : Finset ℕ)),
    sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), sum_singleton,
    he, Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- The fallback performs at most this many bounded-distance trials even
when the ciphertext was chosen by a malicious sender. -/
theorem trials_bound : trials.card ≤ 30260 :=
  cap (Iio 14) extra (Fin.card_Iio _) extra_card

/-- Sufficient for the true codeword to appear in the fallback list. -/
def Covers (T : Finset (Finset Pos)) (E : Finset Pos) : Prop :=
  ∃ F ∈ T, F ⊆ E ∧ (E \ F).card ≤ 4

def Covered := Covers trials

theorem small (E : Finset Pos) (h : E.card ≤ 4) : Covered E := by
  exact ⟨∅, mem_union_left _ (mem_powerset.mpr (empty_subset _)), empty_subset _, by simpa⟩

theorem wide (E : Finset Pos) (h : (E \ Iio (14 : Pos)).card ≤ 4) : Covered E := by
  refine ⟨E ∩ Iio 14, mem_union_left _ (mem_powerset.mpr inter_subset_right),
    inter_subset_left, ?_⟩
  have e : E \ (E ∩ Iio 14) = E \ Iio 14 := by ext; simp
  rwa [e]

theorem narrow (E : Finset Pos) (lo : 5 ≤ E.card) (hi : E.card ≤ 9)
    (h : (E \ Iio (limit (E.card - 4))).card ≤ 4) : Covered E := by
  let j := E.card - 4
  have hj : j ∈ Icc 1 5 := mem_Icc.mpr (by unfold j; omega)
  have hc := card_sdiff_add_card_inter E (Iio (limit j))
  change (E \ Iio (limit j)).card ≤ 4 at h
  obtain ⟨F,hF,he⟩ := exists_subset_card_eq (s := E ∩ Iio (limit j)) (n := j) (by
    have : j = E.card - 4 := rfl
    omega)
  have sub := hF.trans inter_subset_left
  refine ⟨F, ?_, sub, ?_⟩
  · by_cases is : F ⊆ Iio (14 : Pos)
    · exact mem_union_left _ (mem_powerset.mpr is)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨hF.trans inter_subset_right,he⟩,
          fun h' => is (mem_powersetCard.mp h').1⟩⟩)
  · rw [card_sdiff_of_subset sub, he]
    unfold j
    omega

/-- Select at most ten actual errors, five beyond the relevant prefix. -/
theorem witnesses (E : Finset Pos) (miss : ¬ Covered E) :
    ∃ F ⊆ E, 5 ≤ F.card ∧ F.card ≤ 10 ∧
      5 ≤ (F \ Iio (limit (F.card - 4))).card := by
  have lo : 5 ≤ E.card := Nat.lt_of_not_ge (fun h => miss (small E h))
  by_cases hi : E.card ≤ 9
  · exact ⟨E, Subset.rfl, lo, by omega, Nat.lt_of_not_ge (fun h => miss (narrow E lo hi h))⟩
  have big : 5 ≤ (E \ Iio (14 : Pos)).card := Nat.lt_of_not_ge (fun h => miss (wide E h))
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq big
  have sub : A ⊆ E := hA.trans sdiff_subset
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (s := E \ A) (n := 5) (by
    rw [card_sdiff_of_subset sub]; omega)
  have hd : Disjoint A B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hB h')).2 h
  have size : (A ∪ B).card = 10 := by rw [card_union_of_disjoint hd, ha, hb]
  refine ⟨A ∪ B, union_subset sub (hB.trans sdiff_subset), by omega, size.le, ?_⟩
  rw [size, ← ha]
  exact card_le_card (fun i hi => mem_sdiff.mpr
    ⟨mem_union_left _ hi, (mem_sdiff.mp (hA hi)).2⟩)

end QromOT.BatchOT.Grouped.Eight.Fallback
