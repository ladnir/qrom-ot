import QromOT.Grouped.EightDecodeLive

/-! # Counting decoder witnesses in the original unsorted coordinates -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

theorem linear (a b : Seed) : encode (a+b) = encode a + encode b := by
  funext i
  simp only [encode, codePoly, map_add, mul_add, Polynomial.add_modByMonic,
    Pi.add_apply, Polynomial.coeff_sub, Polynomial.coeff_add]
  abel

def codeSupports : Finset (Finset Pos) :=
  univ.filter fun D => ∃ b, D = diff (word 0) (word b)

private theorem equivDiff (a b : Seed) (i : Pos) :
    (word a i ≠ word b i) ↔ (word 0 i ≠ word (a+b) i) := by
  have h : encode 0 = 0 := by
    have e := linear 0 0
    rw [zero_add] at e
    exact (add_eq_left.mp e.symm)
  simp only [word,bitword,linear,h,Pi.add_apply,Pi.zero_apply]
  generalize encode a (position i) = x
  generalize encode b (position i) = y
  revert x y
  decide

theorem to_physical (z : Pos → ℕ) (m : Seed) {D : Finset Pos} (h : D ∈ supports z m) :
    D.map (sort z).toEmbedding ∈ codeSupports := by
  obtain ⟨b,rfl⟩ := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,m+b,?_⟩
  ext i
  simp only [mem_map_equiv,diff,mem_filter,mem_univ,true_and,sortedWord,Function.comp_apply,
    Equiv.apply_symm_apply,equivDiff m b]

def witnessCost (a : Pos → ℕ) : ℝ :=
  listCharge a + (∑ j ∈ Icc 9 18, ((bad a modulus j ∩ codeSupports).card : ℝ)) +
    (bad a modulus 19).card

theorem dominate (z a : Pos → ℕ) (m : Seed)
    (h : ∀ i, weights z m i ≤ a (sort z i)) :
    cost z m ≤ witnessCost a := by
  have step (j : ℕ) {D : Finset Pos} (hz : D ∈ bad (weights z m) modulus j) :
      D.map (sort z).toEmbedding ∈ bad a modulus j := by
    obtain ⟨hc,he⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_,?_⟩
    · simpa only [mem_powersetCard,subset_univ,true_and,card_map] using hc
    · rw [card_map, sum_map]
      exact he.trans (sum_le_sum (fun i _ => h i))
  have mono (j : ℕ) : (bad (weights z m) modulus j).card ≤ (bad a modulus j).card :=
    card_le_card_of_injOn (fun D => D.map (sort z).toEmbedding)
      (fun _ hD => step j hD) (map_injective _).injOn
  refine add_le_add (add_le_add ?_ ?_) (Nat.cast_le.mpr (mono 19))
  · exact sum_le_sum fun e _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr (mono _)) (by positivity)
  · refine sum_le_sum fun j _ => Nat.cast_le.mpr ?_
    refine card_le_card_of_injOn (fun D => D.map (sort z).toEmbedding) ?_ (map_injective _).injOn
    intro D hD
    exact mem_inter.mpr ⟨step j (mem_inter.mp hD).1, to_physical z m (mem_inter.mp hD).2⟩

end QromOT.BatchOT.Grouped.Eight.BCH
