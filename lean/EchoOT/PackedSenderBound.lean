module

public import EchoOT.SenderBound
public import EchoOT.PackedSender

/-!
# Corrupt-sender bound for packed Regev

The packed receiver uses bounded signed errors and its total packed decoder.
The same setup matrix determines the LWE keys and the protocol encryption.
-/

public section

namespace EchoOT.PackedSenderBound

open ReceiverPrefix (Setup Key)
open PackedReceiverMachine (Scheme)
open SenderBound SenderSoundness
open Cslib.Quantum

variable {q N n m ℓ w : ℕ} [Fact q.Prime]
variable {Q V Z M T L Proof PC SC : Type}
variable [Fintype Q] [DecidableEq Q] [Fintype Z] [Fintype M] [Fintype T] [Fintype L]

/-- A fixed reference table supplies the table fields of the primitive record.
The measured execution and the genuine verifier receive the current sampled tables. -/
@[expose] def reference (defaultProof : V) : ProofInterface.Tables (Key q N) Q V :=
  (fun _ => 0, fun _ => defaultProof)

/-- At each public setup the receipt schedule and its replay use the same packed
primitives and the same proof scheme. -/
structure Experiment (q N n m ℓ w : ℕ) (Q V Z M T L Proof PC SC : Type) [Fact q.Prime]
    [Fintype Q] [DecidableEq Q] [Fintype Z] [Fintype M] [Fintype T] [Fintype L]
    (g : ℕ) (hg : 0 < g) (B : ℕ) where
  defaultProof : V
  scheme : Setup q N n → Scheme Q V Proof PC SC q N n m g
  mrCode : Key q N ↪ BitVec w
  proofCode : V ↪ BitVec w
  state : ProofInterface.Workspace (Key q N) Q Z w
  normalized : ‖state‖ = 1
  before : Setup q N n → MeasuredQueries.Schedule (Key q N ⊕ Q) w Z M
  choice : Setup q N n → M → Option Bool
  after : (A : Setup q N n) → FlightReplay
    (PackedSender.primitives (ℓ := ℓ) A g hg B (scheme A) (reference defaultProof)) Q Z M T L w
  receipt : Setup q N n → Real.Branches (Key q N) → Protocol.Family q N Q Z M T w
  receipt_eq : ∀ A t history, (receipt A t).forHistory history = (after A).confirm history t

namespace Experiment

variable {g B : ℕ} {hg : 0 < g}
variable (E : Experiment q N n m ℓ w Q V Z M T L Proof PC SC g hg B)

/-- The normal keys, exact packed ciphertexts and decoder are all from the
same protocol instance. -/
abbrev protocol : SenderBound.Protocol q N n w Q V Z M T L SC where
  primitives := fun A => PackedSender.primitives (ℓ := ℓ) A g hg B (E.scheme A)
    (reference E.defaultProof)
  secret := fun _ s => s
  scheme := E.scheme
  mrCode := E.mrCode
  proofCode := E.proofCode
  state := E.state
  normalized := E.normalized
  before := E.before
  choice := E.choice
  after := E.after

theorem normal_on_support (noise : PMF (ZMod q))
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ)) :
    E.protocol.NormalOnSupport noise := by
  intro A seed sampled
  obtain ⟨err, he⟩ := PackedSender.normal_key_on_seed_support (ℓ := ℓ) A g hg B
    (E.scheme A) (reference E.defaultProof) noise supported seed sampled
  exact ⟨err, he.symm⟩

theorem challenge_correct (spacing : 2 * N * B < q / 2 ^ g) :
    ∀ A, ChallengeCorrect (E.protocol.primitives A) :=
  fun A => PackedSender.challenge_correct A g hg B (E.scheme A) (reference E.defaultProof) spacing

variable [Fintype V] [Nonempty V] [Fintype PC] [Fintype SC]

/-- The measured corrupt-sender bound with concrete packed correctness.
The remaining security premises are proof soundness and admission of the
soundness observer. The LWE term is the advantage of the explicit reduction. -/
theorem honest_to_extracted (noise : PMF (ZMod q)) (queries : ℕ)
    (budget : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries)
    (spacing : 2 * N * B < q / 2 ^ g)
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ))
    (tests : ∀ A, E.protocol.TestClass A) {εcmp εsnd εzk : ℝ}
    (secure : ∀ A, ProofInterface.Satisfies (ProofInterface.relation (E.protocol.primitives A))
      (E.protocol.scheme A) (tests A) εcmp εsnd εzk)
    (admitted : ∀ A mr (seeds : Protocol.Seeds q N n),
      (∀ j, seeds j ∈ (SenderLWE.seedLaw noise).support) →
      (tests A).soundness ((E.protocol.trialAt E.receipt A mr seeds).soundnessTest 0)) :
    |E.protocol.experiment.rawAccept noise - E.protocol.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss q N queries +
        SenderLWE.advantage noise (E.protocol.experiment.reduction noise) + εsnd :=
  E.protocol.honest_to_extracted E.receipt E.receipt_eq noise queries budget
    (E.normal_on_support noise supported) (E.challenge_correct spacing) tests secure admitted

end Experiment

end EchoOT.PackedSenderBound
