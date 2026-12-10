module

public import EchoOT.InteractiveHonest
public import EchoOT.InteractiveSender
public import EchoOT.InteractiveSenderBound
public import EchoOT.InteractiveSenderLate
public import EchoOT.InteractiveSenderProof
public import EchoOT.InteractiveReceiverBound
import all EchoOT.PackedInstance
import all EchoOT.InteractiveSimulator

/-! The simulator for the canonical packed protocol. Its single
dispatch selects one of the three typed ideal role programs using the
public corruption header. The wrapped adversary is the controller on
the ordinary side of the shared runner. -/

public section

namespace EchoOT.Interactive.Packed

open LocalUC PackedInstance PackedCodec
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (proof : ∀ j, Format (Proof j)) (value : ∀ j, Format (V j))

abbrev ports := PackedPorts.ports p B D proof value
noncomputable abbrev world := instanceAt p B D (ports p B D proof value)

variable [∀ j, Fintype (PC j)] [∀ j, Fintype (SC j)]

/-- The static simulator can be fixed before choosing any environment,
corruption arm, activation budget, or entangled reference state. -/
noncomputable def simulator : Simulator (world p B D proof value) :=
  Simulator.ofArms (world p B D proof value)
    (Honest.arm p B D proof value)
    (InteractiveSender.arm p B D (ports p B D proof value))
    (fun i => Receiver.arm p B D (ports p B D proof value) i)

section Scores

open Cslib.Quantum NativeReplay NativeReplayActors NativeReplayScheduler

variable [∀ j, Fintype (Q j)]
variable (i : ℕ) (Z Adv : Controller D.oracle)
variable {R : Type} [Fintype R] (v : World Z Adv (R := R) i)

local instance publicFinite : Fintype ((world p B D proof value).Public i) :=
  inferInstanceAs (Fintype (p.Matrix i))

/-- The exact ideal probability for the selected legal static corruption. -/
noncomputable def idealAccept (C : Finset (Fin 2)) : ℝ :=
  (simulator p B D proof value).score i (Corruption.header C) Z Adv v

set_option backward.isDefEq.respectTransparency false in
/-- The honest role's bound contains the actual completeness and LWE
experiment scores. -/
theorem honest_bound (security : ℕ) (unit : ‖v‖ = 1)
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) :
    |(world p B D proof value).realAccept i ∅ Z Adv v -
      idealAccept p B D proof value i Z Adv v ∅| ≤
      Honest.loss p B D proof value i Z Adv v ((2 : ℚ)^security)⁻¹ := by
  unfold idealAccept simulator
  rw [show Corruption.header ∅ = .honest from Corruption.header_parties .honest]
  exact Honest.real_ideal p B D proof value i Z Adv v _ _ _ (by positivity) unit spacing

variable {W : ℕ} (J : ℕ) (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (room : Room Z Adv i W)
variable (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ J)
variable (ac : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ J)
variable (unit : ‖v‖ = 1)

noncomputable def receiverLoss (security : ℕ) : ℝ :=
  Receiver.proofAdvantage p B D (ports p B D proof value) i Z Adv v fits room J unit +
    (2 * (NativeReceiverTwoKey.layers p D i Z Adv J : ℝ) + 1)^4 / 2^(4*security+2) +
    ReceiverSwitch.switchCost (p.challenge i) (p.message i) (p.packing i) ((2 : ℚ)^security)⁻¹

include zc ac in
set_option backward.isDefEq.respectTransparency false in
/-- Corrupt-receiver analysis uses the same static simulator dispatch and
the original native environment and wrapped adversary. -/
theorem receiver_bound (security : ℕ)
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i) :
    |(world p B D proof value).realAccept i {1} Z Adv v -
      idealAccept p B D proof value i Z Adv v {1}| ≤
      receiverLoss p B D proof value i Z Adv v J fits room unit security := by
  have same : idealAccept p B D proof value i Z Adv v {1} =
      Receiver.idealScore p B D (ports p B D proof value) i Z Adv v := by
    unfold idealAccept simulator
    rw [show Corruption.header {1} = .receiver from Corruption.header_parties .receiver]
    exact Receiver.simulator_receiver_score p B D (ports p B D proof value) i Z Adv v
      (Honest.arm p B D proof value) (InteractiveSender.arm p B D (ports p B D proof value))
  rw [same]
  exact Receiver.case_bound p B D (ports p B D proof value) i Z Adv v fits room J zc ac unit security dimension

omit [∀ j, Fintype (Q j)] in
set_option backward.isDefEq.respectTransparency false in
theorem idealSender_score :
    idealAccept p B D proof value i Z Adv v {0} =
      InteractiveSender.idealScore p B D (ports p B D proof value) i Z Adv v := by
  unfold idealAccept simulator
  rw [show Corruption.header {0} = .sender from Corruption.header_parties .sender]
  exact InteractiveSender.simulator_sender_score p B D (ports p B D proof value) i Z Adv v
    (Honest.arm p B D proof value) (fun k a => Receiver.arm p B D (ports p B D proof value) k a)

end Scores

section Loss

open Cslib.Quantum NativeReplay NativeReplayActors NativeReplayScheduler

variable [∀ j, Fintype (Q j)]
variable (i : ℕ) (Z Adv : Controller D.oracle) {W : ℕ} (J : ℕ)
  (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W) (room : Room Z Adv i W)
  {R : Type} [Fintype R] (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

noncomputable def senderLoss : ℝ :=
  InteractiveSender.extractionLoss p B D (ports p B D proof value) i fits Z Adv room J
    (D.mrAddress i 0) 0 v unit + InteractiveSender.timingLoss p i (Z.activations.eval i) (Adv.activations.eval i) J

/-- The concrete reduction scores and explicit statistical losses for the
selected corruption arm. The replay bounds depend on the controllers. -/
noncomputable def loss (security : ℕ) : Corruption → ℝ
  | .honest => Honest.loss p B D proof value i Z Adv v ((2 : ℚ)^security)⁻¹
  | .sender => senderLoss p B D proof value i Z Adv J fits room v unit
  | .receiver => receiverLoss p B D proof value i Z Adv v J fits room unit security

variable (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ J)
variable (ac : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ J)

include zc ac in
set_option backward.isDefEq.respectTransparency false in
theorem sender_bound
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) :
    |(world p B D proof value).realAccept i {0} Z Adv v -
      idealAccept p B D proof value i Z Adv v {0}| ≤
      senderLoss p B D proof value i Z Adv J fits room v unit := by
  rw [idealSender_score]
  exact InteractiveSender.native_to_ideal p B D (ports p B D proof value) i Z Adv
    fits room J (D.mrAddress i 0) 0 v unit zc ac spacing

include zc ac in
set_option backward.isDefEq.respectTransparency false in
/-- A single static simulator serves every legal corruption and retains the
same entangled observer state as the real experiment. The loss uses the
actual primitive experiments and the explicit statistical and QROM charges.
`NativeReplayScheduler.exists_global_caps` fixes the replay bounds from the
two controllers before choosing their reference state. -/
theorem real_ideal (C : Finset (Fin 2)) (legal : C.card ≤ 1) (security : ℕ)
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i) :
    |(world p B D proof value).realAccept i C Z Adv v -
      idealAccept p B D proof value i Z Adv v C| ≤
      loss p B D proof value i Z Adv J fits room v unit security (Corruption.header C) := by
  have same := Corruption.parties_header C legal
  generalize hc : Corruption.header C = c at same ⊢
  rw [← same]
  cases c with
  | honest =>
    exact honest_bound p B D proof value i Z Adv v security unit spacing
  | sender =>
    exact sender_bound p B D proof value i Z Adv J fits room v unit zc ac spacing
  | receiver =>
    exact receiver_bound p B D proof value i Z Adv v J fits room zc ac unit security dimension

end Loss

end EchoOT.Interactive.Packed
