module

public import EchoOT.BatchOT.AdaptiveFSCount
import all EchoOT.BatchOT.AdaptiveFSCount

/-! # Variable-width adaptive Fiat–Shamir structural bound

The two independent random tables are counted in order. The first count bounds
the number of bad seeds simultaneously over all salts and pairs of label vectors.
Conditioning on that table, the second count bounds the number of bad digest
answers simultaneously over all first digests and all label vectors.
-/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.General.Realization.AsymFS

open EchoOT.BatchOT.FS Cslib.Quantum Finset
open scoped BigOperators Classical

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Two finite table counts with a common security parameter. The two union
bounds allow the shape and first digest to be chosen after seeing the tables. -/
structure CountBudget (sec seeds digests shapes : ℕ) where
  sliceNum : ℕ
  sliceDen : ℕ
  seedCutoff : ℕ
  seedMoment : ℕ
  digestCutoff : ℕ
  digestMoment : ℕ
  sliceNum_pos : 0 < sliceNum
  seedCutoff_pos : 0 < seedCutoff
  seedSlack : 2 * (seeds * sliceNum) ≤ (seedCutoff + 1 - seedMoment) * sliceDen
  seedUnion : 2^sec * shapes ≤ 2^seedMoment
  digestSlack : 2 * (digests * seedCutoff) ≤ (digestCutoff + 1 - digestMoment) * seeds
  digestUnion : 2^sec * (digests * shapes) ≤ 2^digestMoment
  density : digestCutoff * 2^sec ≤ digests

/-- Query loss for the binding oracle plus the two exceptional-table charges. -/
def loss (sec q : ℕ) : ℝ := ((2 * (q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec

theorem loss_nonneg (sec q : ℕ) : 0 ≤ loss sec q := by
  unfold loss
  positivity

private theorem unionAtBits {J A : Type} [Fintype J] [Fintype A]
    (p : J → A → Prop) {sec r : ℕ} (hUnion : 2^sec * Fintype.card J ≤ 2^r)
    (h : ∀ j, (univ.filter (p j)).card * 2^r ≤ Fintype.card A) :
    (univ.filter fun a => ∃ j, p j a).card * 2^sec ≤ Fintype.card A := by
  classical
  let n := (univ.filter fun a => ∃ j, p j a).card
  have hsum := FS.unionCount p (2^r) h
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hzero | hpos
  · have := Fintype.card_eq_zero_iff.mp hzero
    simp
  · refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      _ = n * (2^sec * Fintype.card J) := Nat.mul_assoc ..
      _ ≤ n * 2^r := Nat.mul_le_mul_left _ hUnion
      _ ≤ Fintype.card A * Fintype.card J := hsum.trans_eq (Nat.mul_comm ..)

private theorem countMean {A : Type} [Fintype A] [Nonempty A]
    (p : A → Prop) [DecidablePred p] {sec : ℕ}
    (h : (univ.filter p).card * 2^sec ≤ Fintype.card A) :
    (𝔼 a : A, if p a then (1 : ℝ) else 0) ≤ 1 / (2 : ℝ)^sec := by
  have k := FS.countedProbability p (w := 2^sec) (by positivity) h
  exact_mod_cast k

theorem averageSparse {Seed X V Ω I : Type}
    [Fintype Seed] [Fintype X] [Fintype V] [Fintype Ω] [DecidableEq Seed] [DecidableEq X]
    [Nonempty Seed] [Nonempty X] [Nonempty Ω]
    {sec : ℕ} (b : CountBudget sec (Fintype.card Seed) (Fintype.card X) (Fintype.card V))
    (bad : V → Ω → Prop)
    (hrate : ∀ v, b.sliceDen * (univ.filter (bad v)).card ≤ b.sliceNum * Fintype.card Ω)
    (test : (Seed → Ω) → (X → X → Seed) → (I → X → Bool) → ℝ)
    (shape : (Seed → Ω) → (X → X → Seed) → I → V)
    (first : (Seed → Ω) → (X → X → Seed) → I → X)
    (query : ℝ) (hq : 0 ≤ query) (bounded : ∀ t f m, test t f m ≤ 1)
    (sparse : ∀ t f mark,
      (∀ i, (𝔼 x : X, if mark i x then (1 : ℝ) else 0) ≤ 1 / (2 : ℝ)^sec) →
      test t f mark ≤ (1 / (2 : ℝ)^sec) * query) :
    (𝔼 t : Seed → Ω, 𝔼 f : X → X → Seed, test t f (fun i x =>
      decide (bad (shape t f i) (t (f (first t f i) x))))) ≤
      (query + 2) / (2 : ℝ)^sec := by
  classical
  let A (t : Seed → Ω) := ∃ v, b.seedCutoff ≤ (univ.filter fun s => bad v (t s)).card
  let E (t : Seed → Ω) (f : X → X → Seed) := ∃ dv : X × V,
    b.digestCutoff ≤ (univ.filter fun x => bad dv.2 (t (f dv.1 x))).card
  let d : ℝ := 1 / (2 : ℝ)^sec
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ha : (𝔼 t : Seed → Ω, if A t then (1 : ℝ) else 0) ≤ d := by
    apply countMean A (sec := sec)
    let event (v : V) (t : Seed → Ω) := b.seedCutoff ≤ (univ.filter fun s => bad v (t s)).card
    have each (v) : (univ.filter (event v)).card * 2^b.seedMoment ≤ Fintype.card (Seed → Ω) := by
      simpa only [event, FS.predCount, ← Nat.card_eq_fintype_card] using FS.tableTailPower (fun (_ : Seed) o => bad v o)
        b.seedCutoff b.seedMoment b.sliceNum b.sliceDen 2
        (Nat.mul_pos Fintype.card_pos b.sliceNum_pos) (fun _ => hrate v) b.seedSlack
    simpa only [A, event, FS.predCount] using unionAtBits event b.seedUnion (fun v => by simpa only [FS.predCount] using each v)
  have he (t) (ht : ¬ A t) : (𝔼 f : X → X → Seed, if E t f then (1 : ℝ) else 0) ≤ d := by
    apply countMean (E t) (sec := sec)
    let event (dv : X × V) (f : X → X → Seed) :=
      b.digestCutoff ≤ (univ.filter fun x => bad dv.2 (t (f dv.1 x))).card
    have each (dv : X × V) :
        (univ.filter (event dv)).card * 2^b.digestMoment ≤ Fintype.card (X → X → Seed) := by
      let row (f : X → Seed) :=
        b.digestCutoff ≤ (univ.filter fun x => bad dv.2 (t (f x))).card
      have hr : Fintype.card Seed * (univ.filter fun s => bad dv.2 (t s)).card ≤
          b.seedCutoff * Fintype.card Seed := by
        rw [mul_comm (Fintype.card Seed)]
        exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_ge fun h => ht ⟨dv.2, h⟩))
      have hrow : (univ.filter row).card * 2^b.digestMoment ≤ Fintype.card (X → Seed) := by
        simpa only [row, FS.predCount, ← Nat.card_eq_fintype_card] using FS.tableTailPower (fun (_ : X) s => bad dv.2 (t s))
          b.digestCutoff b.digestMoment b.seedCutoff (Fintype.card Seed) 2
          (Nat.mul_pos Fintype.card_pos b.seedCutoff_pos) (fun _ => hr) b.digestSlack
      have lift := FS.marginalCount (Equiv.funSplitAt dv.1 (X → Seed)) row (event dv)
        (fun _ => Iff.rfl) (2^b.digestMoment) 1
        (by simpa only [one_mul, FS.predCount, ← Nat.card_eq_fintype_card] using hrow)
      simpa only [one_mul, FS.predCount, ← Nat.card_eq_fintype_card] using lift
    have u : 2^sec * Fintype.card (X × V) ≤ 2^b.digestMoment := by
      simpa only [Fintype.card_prod] using b.digestUnion
    simpa only [E, event, FS.predCount] using unionAtBits event u (fun v => by simpa only [FS.predCount] using each v)
  let mark (t : Seed → Ω) (f : X → X → Seed) (i : I) (x : X) :=
    decide (bad (shape t f i) (t (f (first t f i) x)))
  have good (t f) (hf : ¬ E t f) : test t f (mark t f) ≤ d * query := by
    apply sparse
    intro i
    have h := Nat.le_of_lt (Nat.lt_of_not_ge (fun hi => hf ⟨(first t f i, shape t f i), hi⟩))
    change (univ.filter fun x => bad (shape t f i) (t (f (first t f i) x))).card ≤
      b.digestCutoff at h
    simpa only [mark, decide_eq_true_eq] using countMean _
      ((Nat.mul_le_mul_right (2^sec) h).trans b.density)
  have cond (t) : (𝔼 f : X → X → Seed, test t f (mark t f)) ≤
      d * query + d + (if A t then 1 else 0) := by
    by_cases ht : A t
    · rw [ite_eq_left ht]
      refine (expect_le_expect fun f _ => bounded t f _).trans ?_
      rw [Fintype.expect_const]
      linarith [mul_nonneg hd hq]
    · rw [ite_eq_right ht, add_zero]
      have hh (f) : test t f (mark t f) ≤ d * query + (if E t f then 1 else 0) := by
        by_cases hf : E t f
        · rw [ite_eq_left hf]
          linarith [bounded t f (mark t f), mul_nonneg hd hq]
        · rw [ite_eq_right hf, add_zero]
          exact good t f hf
      exact (expect_le_expect fun f _ => hh f).trans (by
        rw [expect_add_distrib, Fintype.expect_const]
        exact add_le_add_right (he t ht) _)
  calc
    _ ≤ 𝔼 t : Seed → Ω, (d * query + d + (if A t then 1 else 0)) :=
      expect_le_expect fun t _ => cond t
    _ ≤ d * query + d + d := by
      rw [expect_add_distrib, Fintype.expect_const]
      exact add_le_add_right ha _
    _ = _ := by dsimp [d]; ring

end EchoOT.BatchOT.General.Realization.AsymFS
