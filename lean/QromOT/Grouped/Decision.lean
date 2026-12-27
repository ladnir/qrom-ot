module

public import QromOT.Grouped.ListMiss

/-!
# From bounded-distance trials to a deterministic decision

The decoder first tries the existing errors-and-erasures rule. An early
exit requires a strict distance certificate. Otherwise it selects a
minimum-score trial result and uses the public order to break ties.
The abstract bounded-distance routine must recover within radius four.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Fallback
open Finset Soft169.Decoder
open scoped Classical

abbrev Word := Pos → Bool

def diff (x y : Word) : Finset Pos := univ.filter fun i => x i ≠ y i

def flip (x : Word) (F : Finset Pos) : Word := fun i => if i ∈ F then !(x i) else x i

theorem flip_diff (x y : Word) (F : Finset Pos) (h : F ⊆ diff x y) :
    diff (flip x F) y = diff x y \ F := by
  ext i
  rw [mem_sdiff, diff, mem_filter, diff, mem_filter]
  by_cases hi : i ∈ F
  · have ne : x i ≠ y i := (mem_filter.mp (h hi)).2
    have e : (!x i) = y i := by cases hx : x i <;> cases hy : y i <;> simp_all
    simp [flip,hi,e]
  · simp [flip,hi]

variable {M : Type} [LinearOrder M]
  (encode : M → Word) (bdd : Word → Option M) (hard : Word)

def listed (T : Finset (Finset Pos)) : Finset M :=
  T.biUnion fun F => (bdd (flip hard F)).toFinset

theorem count_listed (T : Finset (Finset Pos)) : (listed bdd hard T).card ≤ T.card := by
  refine (card_biUnion_le (s := T) (t := fun F => (bdd (flip hard F)).toFinset)).trans ?_
  refine le_trans (b := ∑ _ ∈ T, 1) (sum_le_sum fun i _ => ?_) ?_
  · cases bdd (flip hard i) <;> simp
  · simp

theorem count_candidates : (listed bdd hard trials).card ≤ 30260 :=
  (count_listed bdd hard trials).trans trials_bound

variable (T : Finset (Finset Pos))

theorem present (c : M) (radius : ∀ x,
    (diff x (encode c)).card ≤ 4 → bdd x = some c)
    (covered : Covers T (diff hard (encode c))) :
    c ∈ listed bdd hard T := by
  obtain ⟨F,hF,sub,hr⟩ := covered
  refine mem_biUnion.mpr ⟨F,hF,?_⟩
  have hm := radius (flip hard F) (by rwa [flip_diff _ _ _ sub])
  simp [hm]

def pick (A : Finset M) (score : M → ℕ) : Option M := by
  if h : A.Nonempty then
    let m := (A.image score).min' (h.image score)
    let tied := A.filter fun b => score b = m
    have ht : tied.Nonempty := by
      obtain ⟨b,hb,hm⟩ := mem_image.mp ((A.image score).min'_mem (h.image score))
      exact ⟨b,mem_filter.mpr ⟨hb,hm⟩⟩
    exact some (tied.min' ht)
  else exact none

theorem pick_eq (A : Finset M) (score : M → ℕ) (c : M) (hc : c ∈ A)
    (best : ∀ b, b ≠ c → score c < score b) : pick A score = some c := by
  have h : A.Nonempty := ⟨c,hc⟩
  unfold pick
  rw [dite_eq_left h]
  let m := (A.image score).min' (h.image score)
  let tied := A.filter fun b => score b = m
  obtain ⟨b,hb,hm⟩ := mem_image.mp ((A.image score).min'_mem (h.image score))
  have ht : tied.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hm⟩⟩
  change some (tied.min' ht) = some c
  congr 1
  by_contra ne
  have eq := (mem_filter.mp (tied.min'_mem ht)).2
  exact (best _ ne).not_ge (eq.trans_le ((A.image score).min'_le _ (mem_image_of_mem _ hc)))

variable (r : Pos → ℕ) (Q : ℕ)

def losses (c : M) (i : Pos) := loss Q (r i) (hard i) (encode c i)

def total (c : M) := ∑ i, losses encode hard r Q c i

def certified (c : M) : Prop :=
  ∀ I : Finset Pos, I.card = 9 → ∑ i ∈ I, losses encode hard r Q c i < 9*Q

def finish (fast : Option M) : Option M :=
  match fast with
  | some b => if certified encode hard r Q b then some b
      else pick (listed bdd hard T) (total encode hard r Q)
  | none => pick (listed bdd hard T) (total encode hard r Q)

def Separated (encode : M → Word) : Prop :=
  ∀ b c, b ≠ c → 9 ≤ (diff (encode b) (encode c)).card

theorem finish_eq (sep : Separated encode) (hr : ∀ i, r i ≤ Q) (c : M)
    (radius : ∀ x, (diff x (encode c)).card ≤ 4 → bdd x = some c)
    (covered : Covers T (diff hard (encode c)))
    (best : ∀ b, b ≠ c → total encode hard r Q c < total encode hard r Q b)
    (fast : Option M) : finish encode bdd hard T r Q fast = some c := by
  have hp := pick_eq (listed bdd hard T) (total encode hard r Q) c (present encode bdd hard T c radius covered) best
  cases fast with
  | none => exact hp
  | some b =>
    simp only [finish]
    split
    · rename_i h
      by_cases hb : b = c
      · rw [hb]
      exact False.elim ((best b hb).not_ge
        (score_lt univ r hard (encode b) (encode c) (fun i _ => hr i)
          (sep b c hb) (fun I _ hI => h I hI)).le)
    · exact hp

omit [LinearOrder M] in
/-- A tie counts against the decoder. At small weights, charge only
actual difference supports. Large weights require a bad set of size 19. -/
theorem competitor (hr : ∀ i, r i ≤ Q) (b c : M)
    (h : total encode hard r Q b ≤ total encode hard r Q c) :
    let D := diff (encode c) (encode b)
    let a := losses encode hard r Q c
    (D.card < 19 ∧ D ∈ bad a Q D.card) ∨ (bad a Q 19).Nonempty := by
  intro D a
  by_cases hd : 19 ≤ D.card
  · right
    by_contra hn
    exact h.not_gt (score_lt univ r hard (encode c) (encode b) (fun i _ => hr i) hd
      (fun I sub hc => lt_of_not_ge (fun he => hn ⟨I,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨sub,hc⟩,by rw [hc]; exact he⟩⟩)))
  left
  refine ⟨Nat.lt_of_not_ge hd, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩⟩
  have same : ∑ i ∈ univ \ D, losses encode hard r Q c i =
      ∑ i ∈ univ \ D, losses encode hard r Q b i := by
    refine sum_congr rfl fun i hi => ?_
    have he : encode c i = encode b i :=
      Classical.byContradiction fun ne => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, ne⟩)
    rw [losses,losses,he]
  have pair : ∀ i ∈ D, losses encode hard r Q c i + losses encode hard r Q b i = Q+Q := by
    intro i hi
    have ne : encode c i ≠ encode b i := (mem_filter.mp hi).2
    have hri := hr i
    unfold losses
    revert ne
    generalize hard i = t
    generalize encode c i = u
    generalize encode b i = v
    cases t <;> cases u <;> cases v <;> simp [loss] <;> omega
  have sum := sum_congr (s₁ := D) rfl pair
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_add] at sum
  unfold total at h
  rw [← sum_sdiff (subset_univ D) (f := losses encode hard r Q c),
    ← sum_sdiff (subset_univ D) (f := losses encode hard r Q b), same] at h
  unfold a
  omega


/-- A wrong result, including an unsuccessful early attempt followed by
a wrong fallback, implies either list failure or a bad support. -/
theorem failure (sep : Separated encode) (hr : ∀ i, r i ≤ Q) (c : M)
    (radius : ∀ x, (diff x (encode c)).card ≤ 4 → bdd x = some c)
    (fast : Option M) (wrong : finish encode bdd hard T r Q fast ≠ some c) :
    let a := losses encode hard r Q c
    ¬ Covers T (diff hard (encode c)) ∨
    (∃ b, let D := diff (encode c) (encode b)
          9 ≤ D.card ∧ D.card < 19 ∧ D ∈ bad a Q D.card) ∨ (bad a Q 19).Nonempty := by
  intro a
  by_cases h : Covers T (diff hard (encode c))
  · have lose : ¬ ∀ b, b ≠ c → total encode hard r Q c < total encode hard r Q b :=
      fun best => wrong (finish_eq encode bdd hard T r Q sep hr c radius h best fast)
    push Not at lose
    obtain ⟨b,ne,hb⟩ := lose
    rcases competitor encode hard r Q hr b c hb with l | r
    · exact Or.inr (Or.inl ⟨b,sep c b (Ne.symm ne),l⟩)
    · exact Or.inr (Or.inr r)
  · exact Or.inl h

end QromOT.BatchOT.Grouped.Eight.Fallback
