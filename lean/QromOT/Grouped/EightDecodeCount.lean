import QromOT.Grouped.EightDecodeFair

/-! # Witness counts for the actual selected ciphertext -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder Suite.Encoding.Decoding
open QromOT.BatchOT.Grouped.Eight.Ring
open QromOT.BatchOTq.Passive.Dec
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000


abbrev modulus := 2 * half
def weights (z : Pos → ℕ) (m : Seed) :=
  losses (sortedWord (sort z)) (hard z) (rel z) modulus m

def supports (z : Pos → ℕ) (m : Seed) : Finset (Finset Pos) :=
  univ.filter fun D => ∃ b, D = diff (sortedWord (sort z) m) (sortedWord (sort z) b)

theorem in_supports (z : Pos → ℕ) (m b : Seed) :
    diff (sortedWord (sort z) m) (sortedWord (sort z) b) ∈ supports z m := by
  unfold supports
  rw [mem_filter]
  exact ⟨mem_univ _,b,rfl⟩

def listCharge (a : Pos → ℕ) :=
  ∑ e ∈ Icc 5 10, ((bad a modulus (e+5)).card : ℝ) / Fallback.multiplicity e

def competition (z : Pos → ℕ) (m : Seed) :=
  ∑ j ∈ Icc 9 18, ((bad (weights z m) modulus j ∩ supports z m).card : ℝ)

def cost (z : Pos → ℕ) (m : Seed) : ℝ :=
  listCharge (weights z m) + competition z m + (bad (weights z m) modulus 19).card

theorem pointwise (z : Pos → ℕ) (m : Seed) :
    (if decideWord z ≠ m then (1:ℝ) else 0) ≤ cost z m := by
  have hl : 0 ≤ listCharge (weights z m) := sum_nonneg fun _ _ => by positivity
  have hc : 0 ≤ competition z m := sum_nonneg fun _ _ => by positivity
  have hf : (0:ℝ) ≤ (bad (weights z m) modulus 19).card := by positivity
  unfold cost
  split
  · rename_i h
    rcases reduction z m h with miss | ⟨b,small,big,hb⟩ | many
    · have hs := Fallback.sorted (Q := modulus) (rel z) (hard z)
        (sortedWord (sort z) m) (monotone z)
      have hm := charge (weights z m) (diff (hard z) (sortedWord (sort z) m)) hs.1 hs.2
      rw [ite_eq_right miss] at hm
      exact (hm.trans (le_add_of_nonneg_right hc)).trans (le_add_of_nonneg_right hf)
    · let D := diff (sortedWord (sort z) m) (sortedWord (sort z) b)
      have hj : D.card ∈ Icc 9 18 := mem_Icc.mpr ⟨small,Nat.le_of_lt_succ big⟩
      have hp : 0 < (bad (weights z m) modulus D.card ∩ supports z m).card :=
        by
          rw [card_pos]
          refine ⟨D,?_⟩
          rw [mem_inter]
          exact ⟨hb,in_supports z m b⟩
      have h1 : (1:ℝ) ≤ competition z m :=
        le_trans (by exact_mod_cast (show 1 ≤ _ from hp)) (single_le_sum
          (f := fun j => ((bad (weights z m) modulus j ∩ supports z m).card : ℝ))
          (fun _ _ => by positivity) hj)
      exact (h1.trans (le_add_of_nonneg_left hl)).trans (le_add_of_nonneg_right hf)
    · exact (show (1:ℝ) ≤ (bad (weights z m) modulus 19).card by
        exact_mod_cast (show 1 ≤ _ from card_pos.mpr many)).trans
          (le_add_of_nonneg_left (add_nonneg hl hc))
  · exact add_nonneg (add_nonneg hl hc) hf

end QromOT.BatchOT.Grouped.Eight.BCH
