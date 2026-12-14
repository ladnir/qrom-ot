module

public import EchoOT.NativeSenderReceiptMeasured
public import EchoOT.MeasuredFirstFlight
import all EchoOT.MeasuredQueries

/-! Record an already public packet alongside the measured history.
Recording it consumes no oracle query and preserves the residual. -/

public section

namespace EchoOT.NativeSenderReceipt

open Cslib.Quantum Finset
open scoped BigOperators Classical

variable {O : Type} [Fintype O] [DecidableEq O]

variable {Addr Z T : Type} [Fintype Addr] [Fintype Z] [Fintype T] {width : ℕ}

noncomputable def tagged (p : MeasuredQueries.Schedule Addr width Z T) (label : O) :
    MeasuredQueries.Schedule Addr width Z (T × O) :=
  .localStep p (fun _ => MeasuredFirstFlight.mark label)

theorem tagged_score (p : MeasuredQueries.Schedule Addr width Z T) (label : O)
    (k : T × O → AdaptiveProof.Tail Addr Z width) (H : Addr → BitVec width)
    (v : Hybrid.Registers Addr width Z) :
    (AdaptiveProof.Tail.observe (tagged p label) k).score H v =
      (AdaptiveProof.Tail.observe p (fun h => k (h,label))).score H v := by
  classical
  simp only [AdaptiveProof.Tail.score, Fintype.sum_prod_type, tagged, MeasuredQueries.branch,
    MeasuredFirstFlight.residual_mark]
  apply sum_congr rfl
  intro h _
  rw [sum_eq_single label]
  · simp
  · intro o _ neq
    rw [ite_eq_right neq]
    have mass := AdaptiveProof.Tail.score_bounds H (k (h,o)) (0 : Hybrid.Registers Addr width Z)
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at mass
    exact le_antisymm mass.2 mass.1
  · simp

end EchoOT.NativeSenderReceipt
