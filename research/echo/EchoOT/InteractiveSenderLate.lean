module

public import EchoOT.InteractiveSenderColdMeasured
public import EchoOT.InteractiveSenderTapeLaw
import all EchoOT.InteractiveSender
import all EchoOT.InteractiveSimulator
import all EchoOT.PackedInstance

/-! Average the actual interruptible corrupt-sender arm over its measured
cold prefix and its two independently labelled first addresses. -/

public section

namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderIdealReplay NativeSenderIdealTiming

open scoped BigOperators
attribute [local instance] Parameters.prime InteractiveSender.receiverFinite

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (Z Adv : Controller D.oracle)
  {R : Type} [Fintype R] (v : World Z Adv (R := R) i)

local notation "I" => instanceAt p B D ports

local instance lateTableFinite : Fintype (D.oracle.Table i) := by
  let _ := D.oracle.finite i
  infer_instance

noncomputable def idealScore : ℝ :=
  𝔼 A : p.Matrix i, ProofInterface.average (D.oracle.sample i) fun H =>
    let a := arm p B D ports i A
    ProofInterface.average a.draw fun t =>
      NativeVirtualPrelude.accept Z Adv (a.endpoint H t) (a.side H t) (a.before H t)
        ((I).publicWord i {0} A)
        { endpoint := a.initial H t, table := H,
          envLeft := Z.activations.eval i, sideLeft := Adv.activations.eval i } v

omit [∀ j, Fintype (Q j)] in
set_option backward.isDefEq.respectTransparency false in
/-- Static corrupt-sender dispatch runs this arm of the same shared simulator. -/
theorem simulator_sender_score
    (honest receiver : (k : ℕ) → (I).Public k → Interactive.Arm D.oracle k) :
    let _ : Fintype ((I).Public i) := (inferInstance : Fintype (p.Matrix i))
    ((Interactive.Simulator.ofArms (I) honest (arm p B D ports) receiver).score i .sender Z Adv v) =
      idealScore p B D ports i Z Adv v := by
  unfold Interactive.Simulator.score Interactive.Simulator.atTable Interactive.Simulator.ofArms idealScore
  rw [setup_law]
  dsimp only
  exact AdaptiveProof.average_uniform (X := p.Matrix i) _

variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (room : Room Z Adv i W) (cap : ℕ) (physical : D.oracle.Address i) (logical : p.Keys i)
  (unit : ‖v‖ = 1)
  (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
  (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

local notation "Hist(" A ")" => NativeSenderChoice.Hist (W := W) D i I A Z Adv cap
local notation "Mass(" A "," H ")" => choiceWeight D i I A fits Z Adv room cap physical logical H v unit
local notation "Cond(" A "," H "," t ")" =>
  coldConditional p B D ports i A (labelledTape p B i A t) Z Adv fits room cap physical logical H v unit

set_option backward.isDefEq.respectTransparency false in
include zCap aCap in
/-- A fresh uniform labelled address pair can be inserted after the earlier
measured history. The base tape already carries the independent secret
and error for each label. -/
theorem idealScore_measured :
    idealScore p B D ports i Z Adv v =
      𝔼 A : p.Matrix i, ProofInterface.average (D.oracle.sample i) fun H =>
        ProofInterface.average (draw p B i A) fun t =>
          ∑ h : Hist(A), Mass(A,H) h *
            (𝔼 xy : p.Keys i × p.Keys i,
              Cond(A,H,refreshAddresses p B i A t (SenderLWE.label false xy.1 xy.2)) h) := by
  unfold idealScore
  apply Finset.expect_congr rfl
  intro A _
  apply congrArg (ProofInterface.average (D.oracle.sample i))
  funext H
  change ProofInterface.average (draw p B i A) (fun t =>
    NativeVirtualPrelude.accept Z Adv
      (roleEndpoint p B D ports i A (labelledTape p B i A t) H)
      (InteractiveSender.side p B D ports i A (labelledTape p B i A t))
      (synchronize p B D i A (labelledTape p B i A t)) ((I).publicWord i {0} A)
      { endpoint := initial p B i A, table := H,
        envLeft := Z.activations.eval i, sideLeft := Adv.activations.eval i } v) = _
  simp_rw [← cold_initial p B D ports i A Z Adv H,
    cold_measured p B D ports i A _ Z Adv fits room cap physical logical H v unit zCap aCap]
  conv_lhs => rw [refresh_average p B i A]
  apply congrArg (ProofInterface.average (draw p B i A))
  funext t
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun h _ => (Finset.mul_expect _ _ _).symm

end EchoOT.InteractiveSender




