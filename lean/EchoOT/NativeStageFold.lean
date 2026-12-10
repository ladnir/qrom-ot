module

public import EchoOT.NativeStage
public import EchoOT.AdaptiveProof
import all EchoOT.NativeStage

/-! Evaluate a marked native stage under an independent private draw. The public
history can determine the next stage and its terminal quantum measurement. -/
public section
namespace EchoOT.NativeStage
open NativeReplayTimeline NativeReplayFlatten MeasuredQueries
open scoped BigOperators Classical

variable {K Q V Pad : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Nonempty (K i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) {Z X B L Y : Type}
  [Fintype Z] [Fintype X] [Fintype L] [DecidableEq L] [Fintype Y]
  (idle : X) (a : D.oracle.Address i) (k : K i) (cap : ℕ)
  (s : Script (D.oracle.Address i) Z X (D i).answerWidth B) (covers : s.within cap)
  (classify : Option B → L) (H : D.oracle.Table i) (draw : PMF Y)
  (read : Y → B → Physical D i Z → ℝ) (zero : ∀ y b, read y b 0 = 0)
  (next : History X cap → L → State D i Z → ℝ) (empty : ∀ h l, next h l 0 = 0)

include covers empty zero in
theorem average_marked (agree : ∀ h b, (state (Script.control idle) s h).result = some b →
    ∀ v, next h (classify (some b)) (prepare D i a k v) =
      ProofInterface.average draw (fun y => read y b v)) (u : Physical D i Z) :
    (∑ t : History X cap × L, next t.1 t.2
      (branch (ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i)
        (NativeOracleSchedule.proof D i)) (prepare D i a k u)
        (marked D i idle a k cap s classify) t)) =
    ProofInterface.average draw (fun y => s.evaluate (NativeOracleSchedule.native D i H) (read y) u) := by
  rw [sum_marked D i idle a k cap s classify H u next empty]
  simp_rw [Script.schedule_evaluate idle _ s cap covers (read _) (zero _) u]
  rw [AdaptiveProof.average_sum]
  apply Finset.sum_congr rfl
  intro h _
  obtain ⟨b,hb⟩ := Script.result_some s idle cap covers h
  simpa only [tag,hb,Option.map_some,Option.getD_some] using
    agree h b hb (residual (Script.control idle) s (NativeOracleSchedule.native D i H) u h)

end EchoOT.NativeStage
