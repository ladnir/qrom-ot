import QromOT.Grouped.EightCertWalk

/-! # Executable support counts -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
namespace Calc
open Runs

def fixedCap (j : ℕ) (p : Bool) (k : ℕ) :=
  let u := if p then min 4 (j-k) else 0
  binom (308-k) (j-k-u) / binom (j-k) u

def startCap (h : ℕ) :=
  (binom 308 (h+1) - binom 104 (h+1)) + 51 * binom 104 h

def count (j : ℕ) (p : Bool) (k : ℕ) :=
  if k ≤ 1 then fixedCap j p 0 else
    total (fun i => startCap (i+1) * binom (k-1) i * fixedCap j p (k+(i+1))) (min k (j-k))

theorem total_one {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ Icc 1 n, f i := by
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro i _ j _ h; omega
  · intro i hi; rw [mem_Icc] at hi; exact ⟨i-1,mem_range.mpr (by omega),by omega⟩

theorem count_eq (j : ℕ) (p : Bool) (k : ℕ) : count j p k = budget j p k := by
  unfold count budget
  split
  · simp only [fixedCap,packingCap,binom_eq]
  · rw [total_eq,coverCap,← total_one]
    simp only [startCap,endCap,binom_eq,fixedCap,packingCap,Nat.add_sub_cancel]

end Calc

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
