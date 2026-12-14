module

public import EchoOT.InteractiveSenderTimingScore
import all EchoOT.InteractiveSenderTimingScore

/-! Average the corrupt-sender timing loss and join the real and ideal executions. -/

public section
namespace EchoOT.InteractiveSender

open Cslib.Quantum LocalUC PackedInstance NativeReplay NativeReplayActors NativeReplayScheduler
open ProofInterface
attribute [local instance] Parameters.prime InteractiveSender.receiverFinite

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (Z Adv : Controller D.oracle)
  {R : Type} [Fintype R] {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (room : Room Z Adv i W) (cap : ℕ) (physical : D.oracle.Address i) (logical : p.Keys i)
  (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
  (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
  (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

local instance : Fintype (D.oracle.Table i) := by
  let _ := D.oracle.finite i
  infer_instance

/-- The additional loss for delaying the two private writes to the next
live side activation. The last summand charges colliding addresses. -/
noncomputable def timingLoss (environmentBudget adversaryBudget descriptionCap : ℕ) : ℝ :=
  2 * (((2 * environmentBudget + adversaryBudget + 2) * (descriptionCap + 4) : ℕ) : ℝ) *
    Real.sqrt (2 / Fintype.card (p.Keys i)) + (Fintype.card (p.Keys i) : ℝ)⁻¹

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
theorem extraction_to_ideal :
    |extractionScore p B D ports i fits Z Adv room cap physical logical v unit -
      idealScore p B D ports i Z Adv v| ≤ timingLoss p i (Z.activations.eval i) (Adv.activations.eval i) cap := by
  rw [← timingScore_eager p B D ports i Z Adv fits room cap physical logical v unit zCap aCap,
    ← timingScore_late p B D ports i Z Adv fits room cap physical logical v unit zCap aCap]
  unfold timingScore
  simp only [← AdaptiveProof.average_uniform]
  apply average_gap_le
  intro A
  apply average_gap_le
  intro H
  apply average_gap_le
  exact timingSlice_gap p B D ports i A Z Adv fits room cap physical logical H v unit

include zCap aCap in
/-- Corrupt-sender real and logical ideal executions use the same two
controllers and initial joint state. The bound pays the explicit LWE and
soundness games once, followed by the independently sampled timing loss. -/
theorem native_to_ideal
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) :
    |(instanceAt p B D ports).realAccept i {0} Z Adv v - idealScore p B D ports i Z Adv v| ≤
      extractionLoss p B D ports i fits Z Adv room cap physical logical v unit +
        timingLoss p i (Z.activations.eval i) (Adv.activations.eval i) cap :=
  (abs_sub_le _ (extractionScore p B D ports i fits Z Adv room cap physical logical v unit) _).trans
    (add_le_add (native_to_extraction p B D ports i fits Z Adv room cap physical logical v unit zCap aCap spacing)
      (extraction_to_ideal p B D ports i Z Adv fits room cap physical logical v unit zCap aCap))

end EchoOT.InteractiveSender
