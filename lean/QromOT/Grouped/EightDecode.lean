import QromOT.Grouped.EightBCH
import QromOT.Grouped.EightLattice
import Mathlib.Data.Fin.Tuple.Sort

/-! # Systematic BCH decoding of the eight-way hint

Round the two public head polynomials back to the circle and subtract the
head offset. The decoder needs only the secret pair. This is a finite
specification of bounded-distance decoding, without a runtime claim. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000

@[instance_reducible] def order : LinearOrder Seed :=
  LinearOrder.lift' (fun b => List.ofFn (bitword b))
    (fun _ _ h => bitword_inj (List.ofFn_injective h))

attribute [local instance] order

def sortedWord (p : Equiv.Perm Pos) (m : Seed) := word m ∘ p

theorem sorted_separated (p : Equiv.Perm Pos) : Fallback.Separated (sortedWord p) := by
  intro x y h
  refine (separated x y h).trans_eq ?_
  symm
  exact card_bij' (fun i _ => p i) (fun i _ => p.symm i)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,by
      simpa only [sortedWord,Function.comp_apply,Equiv.apply_symm_apply] using (mem_filter.mp hi).2⟩)
    (fun _ _ => p.symm_apply_apply _) (fun _ _ => p.apply_symm_apply _)

def bounded (p : Equiv.Perm Pos) (x : Word) : Option Seed :=
  pick (univ.filter fun b => (diff x (sortedWord p b)).card ≤ 4)
    (fun b => (diff x (sortedWord p b)).card)

theorem radius (p : Equiv.Perm Pos) (m : Seed) (x : Word)
    (h : (diff x (sortedWord p m)).card ≤ 4) : bounded p x = some m := by
  unfold bounded
  refine pick_eq (univ.filter fun b => (diff x (sortedWord p b)).card ≤ 4)
    (fun b => (diff x (sortedWord p b)).card) m ?_ ?_
  · simp only [mem_filter,mem_univ,true_and]
    exact h
  intro b hn
  have hs : diff (sortedWord p b) (sortedWord p m) ⊆
      diff x (sortedWord p b) ∪ diff x (sortedWord p m) := by
    intro i hi
    by_cases he : x i = sortedWord p b i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun hx => (mem_filter.mp hi).2 (he.symm.trans hx)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hc := (sorted_separated p b m hn).trans ((card_le_card hs).trans (card_union_le _ _))
  omega

abbrev ZRing := Negacyclic ℤ 512
abbrev half : ℕ := 154 * 21613

def centered (t : R) : ZRing := Negacyclic.ofCoeffs fun i =>
  let x := (t.coeffs i).val
  if x ≤ 10806 then (x : ℤ) else (x : ℤ) - 21613

def undo (u : Fin 512 → ZMod 154) (o : R) : ZRing :=
  Negacyclic.ofCoeffs fun i => 2 * 21613 * (u i).val - 308 * ((o.coeffs i).val : ℤ)

def predictor (offset s : R × R) (h : Head) : ZRing :=
  let e := (finSumFinEquiv : Fin 512 ⊕ Fin 512 ≃ Fin 1024)
  centered s.1 * undo (fun i => h (e (.inl i))) offset.1 +
    centered s.2 * undo (fun i => h (e (.inr i))) offset.2

def rest (h : Hint) (i : Pos) : ZMod 2 :=
  Sum.elim (fun _ => 0) h.2 ((finSumFinEquiv : Fin 272 ⊕ Fin 36 ≃ Fin 308).symm i)

def coordinates (offset s : R × R) (u : Head) (h : Hint) (d : FieldVector) (i : Pos) : ℕ :=
  let value : ℤ := ((predictor offset s u).coeffs (Fin.castLE (by decide) i)) +
    308 * (d i).val - 77 * 21613 * (h.1 i).val + half * (rest h i).val
  (value % (2 * (half : ℤ))).toNat

def sort (z : Pos → ℕ) := Tuple.sort fun i => reliability half (z i)
def rel (z : Pos → ℕ) (i : Pos) := reliability half (z (sort z i))
def hard (z : Pos → ℕ) (i : Pos) := hardBit half (z (sort z i))
theorem monotone (z : Pos → ℕ) : Monotone (rel z) :=
  Tuple.monotone_sort fun i => reliability half (z i)

def attempt (z : Pos → ℕ) :=
  Soft169.Decoder.decode univ (sortedWord (sort z)) (2 * half) 9 (rel z) (hard z)

def decideWord (z : Pos → ℕ) :=
  (finish (sortedWord (sort z)) (bounded (sort z)) (hard z) trials (rel z) (2*half)
    (attempt z)).getD 0

def decoder : Lattice.Decoder := fun o s u h d => decideWord (coordinates o s u h d)

theorem reduction (z : Pos → ℕ) (m : Seed) (wrong : decideWord z ≠ m) :
    let code := sortedWord (sort z)
    let a := losses code (hard z) (rel z) (2*half) m
    ¬ Covered (diff (hard z) (code m)) ∨
    (∃ b, let D := diff (code m) (code b)
          9 ≤ D.card ∧ D.card < 19 ∧ D ∈ bad a (2*half) D.card) ∨
    (bad a (2*half) 19).Nonempty := by
  dsimp only
  apply Fallback.failure (sortedWord (sort z)) (bounded (sort z)) (hard z) trials (rel z) (2*half)
    (sorted_separated _) (fun _ => Nat.sub_le _ _) m (radius _ m) (attempt z)
  · intro e
    exact wrong (by rw [decideWord,e]; rfl)

end QromOT.BatchOT.Grouped.Eight.BCH
