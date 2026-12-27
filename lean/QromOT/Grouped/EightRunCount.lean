import QromOT.Grouped.EightRuns

/-! # Counting potential run ends across all lags -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback
namespace Runs

def available (d : Lag) :=
  univ.filter fun i : Axis => i.val < 308 ∧ (i+d.val).val < 308

theorem available_bound (d : Lag) :
    (available d).card ≤ max (308-d.val.val) 104 := by
  let f (i : Axis) := if i.val + d.val.val < 512 then i.val else i.val-204
  have key (i : Axis) (h : i ∈ available d) :
      (i.val+d.val.val < 512 ∧ f i = i.val ∧ f i < 308-d.val.val) ∨
      (512 ≤ i.val+d.val.val ∧ f i = i.val-204 ∧ 308-d.val.val ≤ f i ∧ f i < 104) := by
    obtain ⟨_,hi,ht⟩ := mem_filter.mp h
    rw [axis_add] at ht
    unfold f
    split at ht <;> split <;> omega
  rw [← card_range (max _ _)]
  apply card_le_card_of_injOn f
  · intro i hi
    refine mem_range.mpr ?_
    have := key i hi
    omega
  · intro i hi j hj e
    have u := key i hi
    have v := key j hj
    apply Fin.ext
    have := d.property
    omega

private theorem hockey (n h : ℕ) :
    ∑ k ∈ range n, k.choose h = n.choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

def endCap (h : ℕ) :=
  ((308:ℕ).choose (h+1) - (104:ℕ).choose (h+1)) + 51 * (104:ℕ).choose h

theorem endCap_bound (h : ℕ) :
    (∑ d, (available d).card.choose h) ≤ endCap h := by
  have eq : (∑ d : Lag, (max (308-d.val.val) 104).choose h) =
      ∑ i ∈ Ico 53 308, (max i 104).choose h := by
    refine sum_bij (fun d _ => 308-d.val.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d _
      have := d.property
      rw [mem_Ico]; omega
    · intro a _ b _ e
      have := a.property
      have := b.property
      exact Subtype.ext (Fin.ext (by omega))
    · intro i hi
      rw [mem_Ico] at hi
      exact ⟨⟨⟨308-i,by omega⟩,by dsimp; omega⟩,mem_univ _,by dsimp; omega⟩
  refine le_trans (sum_le_sum fun d _ => Nat.choose_le_choose h (available_bound d)) ?_
  rw [eq,← sum_Ico_consecutive (m:=53) (n:=104) (k:=308) _ (by decide) (by decide)]
  rw [sum_congr (s₁:=Ico 53 104) rfl (g:=fun _ => (104:ℕ).choose h)
    (fun i hi => by rw [max_eq_right (mem_Ico.mp hi).2.le])]
  rw [sum_congr (s₁:=Ico 104 308) rfl (g:=fun i => i.choose h)
    (fun i hi => by rw [max_eq_left (mem_Ico.mp hi).1])]
  rw [sum_const,smul_eq_mul,Nat.card_Ico]
  have H := sum_range_add_sum_Ico (fun i => i.choose h) (show (104:ℕ) ≤ 308 by decide)
  rw [hockey,hockey] at H
  unfold endCap
  omega

end Runs

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
