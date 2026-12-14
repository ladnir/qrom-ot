module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# Reliability-ordered errors-and-erasures decoding

Use integer distances with common denominator. If the physical circle has circumference
`q` and its coordinates have denominator `D`, take `Q = D*q` and assign each bit four
times its scaled distance to the received coordinate. The two bit scores sum to `2*Q`.
A threshold charges an erasure once and an unerased error twice. Grouping tied scores
is built into the strict comparison used by every threshold.
-/

@[expose] public section

namespace QromOT.BatchOT.Soft169.Decoder

open Finset

/-- Integer Lee loss of a bit with reliability `r ∈ [0,Q]`, measured from the hard bit. -/
def loss (Q r : ℕ) (hard bit : Bool) : ℕ :=
  if hard = bit then Q - r else Q + r

/-- Errors-and-erasures cost at threshold `Q-t`, expressed using the Lee loss alone. -/
def penalty (Q t a : ℕ) : ℕ :=
  (if t < a then 1 else 0) + (if 2*Q - a ≤ t then 1 else 0)

/-- A tied group is always erased together. The loss formula yields the usual trial cost. -/
theorem penalty_loss {Q r t : ℕ} (hr : r ≤ Q) (ht : t < Q) (hard bit : Bool) :
    penalty Q t (loss Q r hard bit) =
      if r < Q-t then 1 else if hard = bit then 0 else 2 := by
  unfold penalty loss
  split_ifs <;> omega

private theorem sum_lt (Q a : ℕ) :
    ∑ t ∈ range Q, (if t < a then 1 else 0) = min Q a := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

private theorem sum_ge (Q a : ℕ) :
    ∑ t ∈ range Q, (if a ≤ t then 1 else 0) = Q - a := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

/-- Summing the threshold costs gives the exact (scaled) Lee loss. -/
theorem sum_penalty {Q a : ℕ} (ha : a ≤ 2*Q) :
    ∑ t ∈ range Q, penalty Q t a = a := by
  simp only [penalty, sum_add_distrib, sum_lt, sum_ge]
  omega

private theorem penalty_mono (Q t : ℕ) : Monotone (penalty Q t) := by
  intro a b hab
  unfold penalty
  split_ifs <;> omega

variable {ι : Type*} [DecidableEq ι]

/-- Choose the `d` largest scores in a finite set. -/
private theorem exists_top (J : Finset ι) {d : ℕ} (hd : d ≤ J.card) (a : ι → ℕ) :
    ∃ I ⊆ J, I.card = d ∧ ∀ i ∈ I, ∀ j ∈ J, j ∉ I → a j ≤ a i := by
  classical
  obtain ⟨I, hI, hmax⟩ := (J.powersetCard d).exists_max_image
    (fun I => ∑ i ∈ I, a i) (powersetCard_nonempty.mpr hd)
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hI
  refine ⟨I, hsub, hc, ?_⟩
  intro i hi j hj hn
  have hne : j ∉ I.erase i := fun h => hn (mem_of_mem_erase h)
  have hswap : insert j (I.erase i) ∈ J.powersetCard d := by
    apply mem_powersetCard.mpr
    exact ⟨insert_subset hj ((erase_subset i I).trans hsub), by
      rw [card_insert_of_notMem hne, card_erase_add_one hi, hc]⟩
  have hx := hmax _ hswap
  rw [sum_insert hne] at hx
  have hy := sum_erase_add I a hi
  omega

/-- If every `d`-subset has small total Lee loss, one deterministic reliability
threshold gives fewer than `d` errors-and-erasures charges over the entire word. -/
theorem exists_good_threshold (J : Finset ι) (a : ι → ℕ) {Q d : ℕ}
    (hd : d ≤ J.card) (ha : ∀ i ∈ J, a i ≤ 2*Q)
    (hsmall : ∀ I ⊆ J, I.card = d → ∑ i ∈ I, a i < d*Q) :
    ∃ t < Q, ∑ i ∈ J, penalty Q t (a i) < d := by
  obtain ⟨I, hsub, hc, htop⟩ := exists_top J hd a
  have harea : ∑ t ∈ range Q, ∑ i ∈ I, penalty Q t (a i) = ∑ i ∈ I, a i := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_penalty (ha i (hsub hi))
  obtain ⟨t, ht, hcost⟩ : ∃ t ∈ range Q, ∑ i ∈ I, penalty Q t (a i) < d := by
    by_contra! h
    have hl := sum_le_sum h
    rw [harea] at hl
    simp only [sum_const, card_range, smul_eq_mul] at hl
    rw [Nat.mul_comm] at hl
    exact (hsmall I hsub hc).not_ge hl
  refine ⟨t, mem_range.mp ht, ?_⟩
  have hsame : ∑ i ∈ I, penalty Q t (a i) = ∑ i ∈ J, penalty Q t (a i) := by
    apply sum_subset hsub
    intro j hj hjn
    by_contra hn
    have hlow : ∀ i ∈ I, 1 ≤ penalty Q t (a i) := by
      intro i hi
      exact (Nat.one_le_iff_ne_zero.mpr hn).trans (penalty_mono Q t (htop i hi j hj hjn))
    have hle := sum_le_sum hlow
    simp only [sum_const, smul_eq_mul, mul_one, hc] at hle
    omega
  rwa [← hsame]

private theorem larger_sum_lt (J : Finset ι) (a : ι → ℕ) {Q d : ℕ}
    (hd : d ≤ J.card)
    (hsmall : ∀ I ⊆ J, I.card = d → ∑ i ∈ I, a i < d*Q) :
    ∑ i ∈ J, a i < J.card * Q := by
  obtain ⟨I, hsub, hc, htop⟩ := exists_top J hd a
  have hI := hsmall I hsub hc
  obtain ⟨i, hi, hlow⟩ : ∃ i ∈ I, a i < Q := by
    by_contra! h
    have hh := sum_le_sum h
    simp only [sum_const, smul_eq_mul, hc] at hh
    omega
  have hrem : ∑ j ∈ J \ I, a j ≤ (J \ I).card * Q := by
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum fun j (hj : j ∈ J \ I) =>
        (htop i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2).trans hlow.le)
  have hlen := card_sdiff_add_card_eq_card hsub
  rw [← hlen, add_mul, ← sum_sdiff hsub, hc]
  omega

/-- A codeword at Hamming distance at least `d` has strictly greater total Lee loss.
Here `C` is the transmitted word and `B` the competing word. -/
theorem score_lt (J : Finset ι) (r : ι → ℕ) (hard C B : ι → Bool) {Q d : ℕ}
    (hr : ∀ i ∈ J, r i ≤ Q)
    (hd : d ≤ (J.filter fun i => C i ≠ B i).card)
    (hsmall : ∀ I ⊆ J, I.card = d → ∑ i ∈ I, loss Q (r i) (hard i) (C i) < d*Q) :
    ∑ i ∈ J, loss Q (r i) (hard i) (C i) < ∑ i ∈ J, loss Q (r i) (hard i) (B i) := by
  let D := J.filter fun i => C i ≠ B i
  have hsub : D ⊆ J := filter_subset _ _
  have htrue := larger_sum_lt D (fun i => loss Q (r i) (hard i) (C i)) hd
    (fun I hI hc => hsmall I (hI.trans hsub) hc)
  have hpair : ∀ i ∈ D, loss Q (r i) (hard i) (C i) + loss Q (r i) (hard i) (B i) = Q+Q := by
    intro i hi
    have hne : C i ≠ B i := (mem_filter.mp hi).2
    have hri := hr i (hsub hi)
    revert hne; generalize hard i = h; generalize C i = c; generalize B i = b
    cases h <;> cases c <;> cases b <;> simp [loss] <;> omega
  have htotal := sum_congr (s₁ := D) rfl hpair
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_add] at htotal
  have heq : ∑ i ∈ J \ D, loss Q (r i) (hard i) (C i) =
      ∑ i ∈ J \ D, loss Q (r i) (hard i) (B i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hJ, hD⟩ := mem_sdiff.mp hi
    have he : C i = B i := by
      by_contra hn
      exact hD (mem_filter.mpr ⟨hJ, hn⟩)
    rw [he]
  rw [← sum_sdiff hsub (f := fun i => loss Q (r i) (hard i) (C i)),
      ← sum_sdiff hsub (f := fun i => loss Q (r i) (hard i) (B i)), heq]
  omega

/-- Label satisfies the BCH errors-and-erasures radius in at least one threshold trial.
The explicit no-erasure trial is included, even when some reliabilities are zero. -/
def Candidate (J : Finset ι) (r : ι → ℕ) (hard word : ι → Bool) (Q d : ℕ) : Prop :=
  (∑ i ∈ J, (if hard i = word i then 0 else 2)) < d ∨
    ∃ t < Q, ∑ i ∈ J, penalty Q t (loss Q (r i) (hard i) (word i)) < d

omit [DecidableEq ι] in
/-- No errors-and-erasures trial can return two distinct words of a distance-`d` code. -/
theorem threshold_unique (J : Finset ι) (r : ι → ℕ) (hard C B : ι → Bool) {Q d t : ℕ}
    (hr : ∀ i ∈ J, r i ≤ Q) (ht : t < Q)
    (hd : d ≤ (J.filter fun i => C i ≠ B i).card)
    (hC : ∑ i ∈ J, penalty Q t (loss Q (r i) (hard i) (C i)) < d)
    (hB : ∑ i ∈ J, penalty Q t (loss Q (r i) (hard i) (B i)) < d) : False := by
  have hpoint (i) (hi : i ∈ J) : (if C i ≠ B i then 2 else 0) ≤
      penalty Q t (loss Q (r i) (hard i) (C i)) +
      penalty Q t (loss Q (r i) (hard i) (B i)) := by
    rw [penalty_loss (hr i hi) ht, penalty_loss (hr i hi) ht]
    by_cases he : r i < Q-t <;> cases hard i <;> cases C i <;> cases B i <;> simp [he]
  have hle := sum_le_sum hpoint
  simp only [← sum_filter, sum_add_distrib, sum_const, smul_eq_mul] at hle
  omega

variable {Label : Type*} [Fintype Label] [LinearOrder Label]

/-- Specification of reliability-prefix decoding followed by minimum Lee cost. `none`
denotes the empty list. Use the label order induced by lexicographic codeword order to
break ties exactly as in the wire decoder. -/
noncomputable def decode (J : Finset ι) (enc : Label → ι → Bool) (Q d : ℕ)
    (r : ι → ℕ) (hard : ι → Bool) : Option Label := by
  classical
  let candidates := univ.filter fun b => Candidate J r hard (enc b) Q d
  let score := fun b => ∑ i ∈ J, loss Q (r i) (hard i) (enc b i)
  if h : candidates.Nonempty then
    let m := (candidates.image score).min' (h.image score)
    let tied := candidates.filter fun b => score b = m
    have ht : tied.Nonempty := by
      obtain ⟨b, hb, hm⟩ := mem_image.mp ((candidates.image score).min'_mem (h.image score))
      exact ⟨b, mem_filter.mpr ⟨hb, hm⟩⟩
    exact some (tied.min' ht)
  else exact none

/-- The transmitted label is recovered on the finite Lee window of the compact-batch proof. -/
theorem decode_eq (J : Finset ι) (enc : Label → ι → Bool) (Q d : ℕ)
    (r : ι → ℕ) (hard : ι → Bool) (c : Label)
    (hd : d ≤ J.card) (hr : ∀ i ∈ J, r i ≤ Q)
    (hcode : ∀ b, b ≠ c → d ≤ (J.filter fun i => enc c i ≠ enc b i).card)
    (hsmall : ∀ I ⊆ J, I.card = d →
      ∑ i ∈ I, loss Q (r i) (hard i) (enc c i) < d*Q) :
    decode J enc Q d r hard = some c := by
  classical
  have hle (i) (hi : i ∈ J) : loss Q (r i) (hard i) (enc c i) ≤ 2*Q := by
    have := hr i hi
    unfold loss
    split <;> omega
  have hc : Candidate J r hard (enc c) Q d :=
    Or.inr (exists_good_threshold J _ hd hle hsmall)
  let A := univ.filter fun b => Candidate J r hard (enc b) Q d
  have hmem : c ∈ A := mem_filter.mpr ⟨mem_univ _, hc⟩
  have hne : A.Nonempty := ⟨c, hmem⟩
  let score := fun b => ∑ i ∈ J, loss Q (r i) (hard i) (enc b i)
  let m := (A.image score).min' (hne.image score)
  let tied := A.filter fun b => score b = m
  obtain ⟨b, hb, hm⟩ := mem_image.mp ((A.image score).min'_mem (hne.image score))
  have ht : tied.Nonempty := ⟨b, mem_filter.mpr ⟨hb, hm⟩⟩
  unfold decode
  rw [dite_eq_left hne]
  change some (tied.min' ht) = some c
  congr 1
  by_contra hbad
  have hstrict := score_lt J r hard (enc c) _ hr (hcode _ hbad) hsmall
  have hw := (mem_filter.mp (tied.min'_mem ht)).2
  exact hstrict.not_ge (hw.trans_le ((A.image score).min'_le _ (mem_image_of_mem _ hmem)))

/-- Lee distance to a bit center on the integer circle of circumference `2*H`.
The observation `z` uses its canonical representative in `[0,2*H)`. -/
def circleDist (H z : ℕ) (bit : Bool) : ℕ :=
  if bit then (z-H) + (H-z) else min z (2*H-z)

/-- Nearest center, breaking ties toward zero. -/
def hardBit (H z : ℕ) : Bool := decide (circleDist H z true < circleDist H z false)

/-- Scaled reliability of a coordinate. All trial thresholds use this same scale. -/
def reliability (H z : ℕ) : ℕ := 2*H - 4 * min (circleDist H z false) (circleDist H z true)

/-- The abstract GMD score equals four times actual circular distance for either bit. -/
theorem loss_circleDist (H z : ℕ) (hz : z ≤ 2*H) (b : Bool) :
    loss (2*H) (reliability H z) (hardBit H z) b = 4 * circleDist H z b := by
  have hpair : circleDist H z false + circleDist H z true = H := by
    simp [circleDist]
    omega
  unfold loss reliability hardBit
  cases b <;> by_cases h : circleDist H z true < circleDist H z false <;> simp [h] <;> omega

/-- GMD correctness expressed entirely in observed integer residues and code distance.
Clearing denominators in row decryption gives `2*H = 390*q` for head/tail bins 130 and 6. -/
theorem decode_circle (J : Finset ι) (enc : Label → ι → Bool) (H d : ℕ) (z : ι → ℕ)
    (c : Label) (hz : ∀ i ∈ J, z i < 2*H) (hd : d ≤ J.card)
    (hcode : ∀ b, b ≠ c → d ≤ (J.filter fun i => enc c i ≠ enc b i).card)
    (hwindow : ∀ I ⊆ J, I.card = d →
      4 * (∑ i ∈ I, circleDist H (z i) (enc c i)) < d * (2*H)) :
    decode J enc (2*H) d (fun i => reliability H (z i)) (fun i => hardBit H (z i)) =
      some c := by
  apply decode_eq _ _ _ _ _ _ _ hd (fun _ _ => Nat.sub_le _ _) hcode
  intro I hI hc
  have hall := hwindow I hI hc
  rw [mul_sum] at hall
  change (∑ i ∈ I, loss (2*H) (reliability H (z i)) (hardBit H (z i)) (enc c i)) < _
  rw [sum_congr rfl (fun i hi => loss_circleDist H _ (hz i (hI hi)).le (enc c i))]
  exact hall

end QromOT.BatchOT.Soft169.Decoder
