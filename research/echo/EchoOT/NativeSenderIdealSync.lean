module

public import EchoOT.NativeSenderIdealPorts
public import EchoOT.PackedInstance
import all EchoOT.NativeSenderIdealPorts
import all EchoOT.SenderMachine
import all EchoOT.PackedInstance
import all EchoOT.Ideal

/-! Synchronize the packed sender role using the actual private status and
write ports before giving the wrapped adversary its next activation. -/

public section

namespace EchoOT.NativeSenderIdealPorts

open LocalUC PackedInstance NativeSenderChoicePacked
open SenderMachine
open NativeImplementation.Receiver (Driver)

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

noncomputable def firstSync (tape : Tape (primitives p B i A)) (s : State (primitives p B i A)) :
    Driver D.oracle i (State (primitives p B i A)) :=
  lower D i (Instance p B D ports) A (sync (primitives p B i A) tape s)

set_option backward.isDefEq.respectTransparency false in
/-- An early handoff on which the receiver has not chosen is a private status
read. It publishes no address and leaves the live table untouched. -/
theorem early_handoff (tape : Tape (primitives p B i A)) (s : State (primitives p B i A))
    (physical : Live D i (Instance p B D ports) A) (idle : s.phase = .waiting)
    (notReady : physical.endpoint.choice = none) :
    project D i (Instance p B D ports) A
      ((firstSync p B D ports i A tape s).run ((Instance p B D ports).ideal i {0} A) physical) =
      (s,D.tables i physical.table,physical.endpoint) := by
  rw [firstSync, lower_run]
  simp [sync,idle,Program.run,Ideal.scheduleStep,Ideal.readiness,notReady]

set_option backward.isDefEq.respectTransparency false in
/-- On the first post-choice handoff the same native ports install the
labelled two-write table and append the first packet. The status reply
does not contain the receiver choice. -/
theorem ready_handoff (tape : Tape (primitives p B i A)) (s : State (primitives p B i A))
    (physical : Live D i (Instance p B D ports) A) (idle : s.phase = .waiting)
    (ready : physical.endpoint.choice.isSome)
    (seeds : Real.Branches (SenderLWE.Seed (p.q i) (p.rows i) (p.dim i)))
    (addresses : tape.addresses = SenderLWE.labelledAddresses seeds)
    (normal : ∀ b, keys (primitives p B i A) tape b = SenderLWE.normalKey A (seeds b).1)
    (distinct : (seeds false).2 ≠ (seeds true).2) :
    project D i (Instance p B D ports) A
      ((firstSync p B D ports i A tape s).run ((Instance p B D ports).ideal i {0} A) physical) =
      ({s with phase := .challenge, fromReceiver := s.fromReceiver.push (.addresses (SenderLWE.labelledAddresses seeds))},
        SenderLWE.labelledUpdate A (D.tables i physical.table) seeds,physical.endpoint) := by
  rw [firstSync, lower_run]
  obtain ⟨b,issued⟩ := Option.isSome_iff_exists.mp ready
  have status : Ideal.scheduleStep .status physical.endpoint = (Ideal.readiness physical.endpoint,physical.endpoint) := by
    unfold Ideal.scheduleStep
    cases Ideal.readiness physical.endpoint <;> cases physical.endpoint.delivery <;> rfl
  unfold sync
  rw [idle]
  simp only [Program.run, status]
  cases offered : physical.endpoint.offer <;>
    simp only [Ideal.readiness,issued,offered] <;>
    exact launch_labelled A (primitives p B i A) tape seeds s (D.tables i physical.table)
      physical.endpoint addresses normal distinct

end EchoOT.NativeSenderIdealPorts
