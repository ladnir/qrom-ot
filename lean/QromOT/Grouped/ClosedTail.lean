import QromOT.Grouped.ClosedPair
import QromOT.Grouped.Scene
import QromOT.Grouped.TailQuantum

/-! # Charging all discarded ciphertext tails to the caller's query budget -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open Finset Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open scoped Classical BigOperators
open QromOT.BatchOTq.Receiver.Rows

variable [∀ x, Nonempty (S.Value x)] {W Ref β : Type} [Wires W] [Fintype Ref]
    [DecidableEq Ref] [Fintype β]
    (Z : S.Table → ProbOracleComp (ClosedPorts W) β)
    (ρ : Device W Ref) (p : β → S.First)
    (H : RowHiding P) {Q : ℕ} (hz : TableLocal Ref Q Z) {c : ℝ} (hc : 0 < c)

theorem weight_sum : ∑ x, Cells.weight Z ρ x = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Cells.weight,← mul_sum,Cslib.Probability.PMF.sum_toReal,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (by positivity)

include hz hc in
theorem closed_tail :
    (𝔼 T, ∑ y, (closed (Z T) ρ y).toReal * scoreCost H T (p y)
      (only (S.retain H T (p y)))) ≤ S.tailLoss H Q c := by
  have eq : (𝔼 T, ∑ y, (closed (Z T) ρ y).toReal * scoreCost H T (p y)
      (only (S.retain H T (p y)))) =
      ∑ x, Cells.weight Z ρ x * scoreCost H x.2 (p x.1) (only (S.retain H x.2 (p x.1))) := by
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Fintype.sum_prod_type,sum_comm
      (s := (univ : Finset β))]
    simp only [Cells.weight,closed,mul_sum,mul_assoc]
  rw [eq]
  simp only [scoreCost,only,retain,mul_sum]
  rw [sum_comm]
  unfold tailLoss
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  let e := fun x : β × S.Table => S.rms H i x.2 (keys x.2 (p x.1) i)
  let r := fun x => S.best (e x)
  have hk : ∀ x a, e x a ≤ e x (r x) := fun x => S.best_le (e x)
  refine le_trans (le_of_eq ?_) (clip_discard (Cells.weight Z ρ) (fun _ =>
    mul_nonneg (by positivity) ENNReal.toReal_nonneg) (weight_sum Z ρ) e r hk c ?_)
  · refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    exact congrArg (Cells.weight Z ρ x * ·) (S.best_cost _ _ (hk x))
  · intro a b hab
    exact (S.cells i).pair_closed S.layout (Cells.clip_fresh (S.rms H i)
      (S.rms_le H i) (S.rms_side H i) hc (S.rms_mean H i)) hz ρ (fun y => p y i) hab

end QromOT.BatchOT.Grouped.Shape.Encoding
