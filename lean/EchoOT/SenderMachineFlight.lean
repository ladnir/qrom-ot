module

public import EchoOT.SenderMachineNative
public import EchoOT.SenderLWE
import all EchoOT.SenderMachine

/-!
# The two writes and the delivered outputs of the online simulator
-/
public section
namespace EchoOT.SenderMachine

open SenderLWE ReceiverPrefix
variable {q N n : ℕ} [Fact q.Prime] {Q V : Type} [DecidableEq Q]
variable (A : Setup q N n) (P : Real.Primitives (Key q N)) (tape : Tape P)
    (seeds : Real.Branches (Seed q N n))

/-- Two writes in either order install the same labelled pair of keys. -/
theorem launch_labelled (s : State P) (H : ProofInterface.Tables (Key q N) Q V)
    (i : Ideal.State P.Message) (addresses : tape.addresses = labelledAddresses seeds)
    (normal : ∀ b, keys P tape b = normalKey A (seeds b).1)
    (distinct : (seeds false).2 ≠ (seeds true).2) :
    (launch P tape s).run H i =
      ({s with phase := .challenge, fromReceiver := s.fromReceiver.push (.addresses (labelledAddresses seeds))},
       labelledUpdate A H seeds, i) := by
  have dt : tape.addresses false ≠ tape.addresses true := by
    simpa only [addresses, labelledAddresses] using distinct
  rw [run_launch P tape s dt,addresses]
  simp only [labelledAddresses, normal, labelledUpdate, SenderProgramming.updated, distinct, ↓reduceIte]

omit [Fact q.Prime] in
/-- The real sender's queued abort produces no output before receiver delivery. The
simulated delivery submits and releases an ideal abort, which the receiver can poll once. -/
theorem delivered_abort (s : State P) (phase : s.phase = .challenge ∨ s.phase = .payload)
    (verify : ProofInterface.Statement P → P.Proof → ProofInterface.Action Q V false Bool)
    (H : ProofInterface.Tables (Key q N) Q V) (b : Bool) :
    let chosen := (Ideal.inputStep 1 (.choose b) (Ideal.initial P.Message {0})).2
    let out := (deliver P tape verify s .abort).run H chosen
    out.1.phase = .closed ∧
    (Ideal.inputStep 1 .poll out.2.2).1 = some .aborted ∧
    (Ideal.inputStep 1 .poll (Ideal.inputStep 1 .poll out.2.2).2).1 = none := by
  rcases phase with h | h <;> cases b <;> simp [deliver, h, stop, Program.run, Ideal.inputStep,
    Ideal.initial, Ideal.scheduleStep, Ideal.readiness]

omit [Fact q.Prime] in
theorem delivered_payload (s : State P) (phase : s.phase = .payload)
    (verify : ProofInterface.Statement P → P.Proof → ProofInterface.Action Q V false Bool)
    (c : Real.Branches P.MessageCipher) (H : ProofInterface.Tables (Key q N) Q V) (b : Bool) :
    let chosen := (Ideal.inputStep 1 (.choose b) (Ideal.initial P.Message {0})).2
    let out := (deliver P tape verify s (.packet (.payloads c))).run H chosen
    (Ideal.inputStep 1 .poll out.2.2).1 = some (.received (P.decM (tape.secret b) (c b))) := by
  cases b <;> simp [deliver, phase, Program.run, Ideal.initial, Ideal.inputStep,
    Ideal.scheduleStep, Ideal.readiness, Ideal.select]

end EchoOT.SenderMachine
