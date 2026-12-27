module

public import QromOT.Grouped.Fallback
public import QromOT.Algebra.Average

/-!
# Counting witnesses for a missed codeword

A failure forces at least five errors outside one of the six prefixes.
Each five additional positions in the prefix yields a distinct set
of large total Lee loss. The bound counts all of these sets.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Fallback
open Finset
open scoped Classical

def bad (a : Pos → ℕ) (Q j : ℕ) : Finset (Finset Pos) :=
  (univ.powersetCard j).filter fun I => I.card * Q ≤ ∑ i ∈ I, a i

def multiplicity (e : ℕ) : ℕ :=
  ((limit (e-4)).val - (e-5)).choose 5

private theorem paired (a : Pos → ℕ) (Q : ℕ) (A B : Finset Pos)
    (ha : A.card = 5) (hb : B.card = 5)
    (hle : ∀ i ∈ A, ∀ j ∈ B, Q + Q ≤ a i + a j) :
    10 * Q ≤ (∑ i ∈ A, a i) + ∑ j ∈ B, a j := by
  have h := sum_le_sum (s := A) fun i hi => sum_le_sum (s := B) (hle i hi)
  simp only [sum_add_distrib, sum_const, ha, hb, smul_eq_mul, ← mul_sum] at h
  omega

theorem many (a : Pos → ℕ) (Q : ℕ) (E : Finset Pos)
    (hh : ∀ i ∈ E, Q ≤ a i)
    (order : ∀ i j, i < j → j ∈ E → Q + Q ≤ a i + a j)
    (miss : ¬ Covered E) :
    ∃ e ∈ Icc 5 10, multiplicity e ≤ (bad a Q (e+5)).card := by
  obtain ⟨F,sub,lo,hi,he⟩ := witnesses E miss
  let N := limit (F.card - 4)
  let P := Iio N
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq he
  have hAF : A ⊆ F := hA.trans sdiff_subset
  have rem : (F.card - 5) * Q ≤ ∑ i ∈ F \ A, a i := by
    have h := sum_le_sum (s := F \ A) fun i h => hh i (sub (mem_sdiff.mp h).1)
    rwa [sum_const, smul_eq_mul, card_sdiff_of_subset hAF, ha] at h
  have lower : N.val - (F.card - 5) ≤ (P \ F).card := by
    have h₁ := card_sdiff_add_card_inter F P
    have h₂ := card_sdiff_add_card_inter P F
    rw [inter_comm P F, show P.card = N.val from Fin.card_Iio N] at h₂
    change 5 ≤ (F \ P).card at he
    omega
  let sets := (P \ F).powersetCard 5
  refine ⟨F.card, mem_Icc.mpr ⟨lo,hi⟩, ?_⟩
  have count : multiplicity F.card ≤ sets.card := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose 5 lower
  refine count.trans (card_le_card_of_injOn (fun B => F ∪ B) ?_ ?_)
  · intro B hB
    obtain ⟨sb,hb⟩ := mem_powersetCard.mp hB
    have hd : Disjoint F B := disjoint_left.mpr fun _ hf hb => (mem_sdiff.mp (sb hb)).2 hf
    have pair := paired a Q A B ha hb (fun i h j hj =>
      order j i (lt_of_lt_of_le (mem_Iio.mp (mem_sdiff.mp (sb hj)).1)
        (not_lt.mp fun lt => (mem_sdiff.mp (hA h)).2 (mem_Iio.mpr lt))) (sub (hAF h))
        |>.trans_eq (Nat.add_comm _ _))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_union_of_disjoint hd,hb]⟩, ?_⟩
    rw [sum_union hd, ← sum_sdiff hAF, card_union_of_disjoint hd, hb]
    have eq : F.card + 5 = (F.card - 5) + 10 := by omega
    rw [eq, add_mul]
    omega
  · have inv (B : Finset Pos) (hb : B ∈ sets) : (F ∪ B) \ F = B := by
      have s := (mem_powersetCard.mp hb).1
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,(mem_sdiff.mp (s h)).2⟩⟩
    intro B hb C hc heq
    exact (inv B hb).symm.trans ((congrArg (fun z => z \ F) heq).trans (inv C hc))


theorem multiplicity_pos (e : ℕ) (he : e ∈ Icc 5 10) : 0 < multiplicity e := by
  have lower : 14 ≤ (limit (e - 4)).val := by unfold limit; split <;> decide
  have := (mem_Icc.mp he).2
  exact Nat.choose_pos (by omega)

/-- The pointwise list-miss bound with losses scaled by four. -/
theorem charge {Q : ℕ} (a : Pos → ℕ) (E : Finset Pos)
    (hh : ∀ i ∈ E, Q ≤ a i)
    (order : ∀ i j, i < j → j ∈ E → Q + Q ≤ a i + a j) :
    (if Covered E then (0:ℝ) else 1) ≤
      ∑ e ∈ Icc 5 10, ((bad a Q (e+5)).card : ℝ) / multiplicity e := by
  split
  · exact sum_nonneg fun _ _ => by positivity
  · rename_i miss
    obtain ⟨e,he,h⟩ := many a Q E hh order miss
    refine le_trans ?_ (single_le_sum
      (f := fun j => ((bad a Q (j+5)).card : ℝ) / multiplicity j)
      (fun _ _ => by positivity) he)
    exact (one_le_div (by exact_mod_cast multiplicity_pos e he)).mpr (by exact_mod_cast h)

/-- No independence assumption on the 308 positions. Each numerator
is the expected number of bad subsets of the indicated cardinality. -/
theorem probability {T : Type} [Fintype T] (p : PMF T) {Q : ℕ}
    (a : T → Pos → ℕ) (E : T → Finset Pos)
    (hh : ∀ t i, i ∈ E t → Q ≤ a t i)
    (order : ∀ t i j, i < j → j ∈ E t → Q + Q ≤ a t i + a t j) :
    average p (fun t => if Covered (E t) then 0 else 1) ≤
      ∑ e ∈ Icc 5 10, average p (fun t => ((bad (a t) Q (e+5)).card : ℝ)) / multiplicity e := by
  refine (average_mono p fun t => charge (a t) (E t) (hh t) (order t)).trans_eq ?_
  simp only [average, mul_sum, ← mul_div_assoc, sum_div]
  exact sum_comm

open Soft169.Decoder in
/-- Sorting by reliability provides both pointwise premises of the
list-miss bound. Ties are allowed, including zero reliability. -/
theorem sorted {Q : ℕ} (r : Pos → ℕ) (hard word : Pos → Bool) (hr : Monotone r) :
    let a := fun i => loss Q (r i) (hard i) (word i)
    let E := univ.filter fun i => hard i ≠ word i
    (∀ i ∈ E, Q ≤ a i) ∧ (∀ i j, i < j → j ∈ E → Q + Q ≤ a i + a j) := by
  intro a E
  constructor
  · intro i hi
    simp [a, loss, (mem_filter.mp hi).2]
  · intro i j hij hj
    have := hr hij.le
    simp only [a, loss, (mem_filter.mp hj).2, ↓reduceIte]
    split <;> omega

end QromOT.BatchOT.Grouped.Eight.Fallback
