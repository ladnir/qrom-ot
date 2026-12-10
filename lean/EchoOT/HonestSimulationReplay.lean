module

public import EchoOT.HonestSimulation
import all EchoOT.Network
import all EchoOT.Real

/-!
# Honest-party replay

The replay retains the real bound inputs and the phase of the four-flight
FIFO. Its network side can use either real packets or a separate public tape.
-/

public section

namespace EchoOT.HonestSimulation

variable {K : Type} {P : Real.Primitives K}

abbrev OfferPair (M : Type) := Option (M × M)

@[expose] def offered {M : Type} : OfferPair M → Ideal.Offer M
  | none => .empty
  | some (l,r) => .pair l r

@[expose] def offeredBranches {M : Type} (m : OfferPair M) : Option (Real.Branches M) :=
  m.map fun (l,r) b => Ideal.select l r b

inductive Replay (M : Type) where
  | waiting (offer : OfferPair M)
  | first (b : Bool) (offer : OfferPair M)
  | second (b : Bool) (offer : OfferPair M)
  | third (b : Bool) (offer : OfferPair M)
  | fourth (b : Bool) (offer : OfferPair M)
  | finished (b : Bool) (l r : M) (polled : Bool)

namespace Replay

variable {M : Type}

@[expose] def phase : Replay M → Phase
  | .waiting _ | .first .. => .first
  | .second .. => .second
  | .third .. => .third
  | .fourth .. => .fourth
  | .finished .. => .finished

@[expose] def choice : Replay M → Option Bool
  | .waiting _ => none
  | .first b _ | .second b _ | .third b _ | .fourth b _ | .finished b .. => some b

@[expose] def offer : Replay M → OfferPair M
  | .waiting m | .first _ m | .second _ m | .third _ m | .fourth _ m => m
  | .finished _ l r _ => some (l,r)

@[expose] def ideal (s : Replay M) : Ideal.State M where
  corruptSender := false
  offer := offered s.offer
  choice := s.choice
  delivery := match s with
    | .finished _ _ _ true => .consumed
    | .finished _ _ _ false => .released
    | _ => .pending

/-- Bind the first valid input in either order and consume a delivered output
on the first poll. The environment may call this port after either terminal state. -/
@[expose] def party (s : Replay M) (i : Fin 2) (x : Ideal.Input M) :
    Option (Ideal.Output M) × Replay M :=
  if i = 0 then
    match x with
    | .offer l r =>
      let m := some (l,r)
      (none, match s with
        | .waiting none => .waiting m
        | .first b none => .first b m
        | .second b none => .second b m
        | .third b none => .third b m
        | .fourth b none => .fourth b m
        | _ => s)
    | _ => (none, s)
  else
    match x, s with
    | .choose b, .waiting m => (none, .first b m)
    | .poll, .finished b l r false => (some (.received (Ideal.select l r b)), .finished b l r true)
    | _, _ => (none, s)

theorem party_ideal (s : Replay M) (i : Fin 2) (x : Ideal.Input M) :
    (Ideal.inputStep i x s.ideal) = Prod.map id ideal (s.party i x) := by
  rcases s with m | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,l,r,polled⟩
  all_goals first | (rcases m with _ | ⟨l,r⟩) | cases polled
  all_goals fin_cases i <;> cases x <;> rfl

theorem party_phase (s : Replay M) (i : Fin 2) (x : Ideal.Input M) :
    (s.party i x).2.phase = s.phase := by
  rcases s with m | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,l,r,polled⟩
  all_goals first | (rcases m with _ | ⟨l,r⟩) | cases polled
  all_goals fin_cases i <;> cases x <;> rfl

@[expose] def deliver {P : Real.Primitives K} (s : Replay P.Message) :
    Network.Query P → Replay P.Message
  | .deliverToSender =>
    match s with
    | .first b m => .second b m
    | .third b m => .fourth b m
    | _ => s
  | .deliverToReceiver =>
    match s with
    | .second b m => .third b m
    | .fourth b (some (l,r)) => .finished b l r false
    | _ => s
  | _ => s

@[expose] def wire (tape : Packets P) (s : Replay P.Message) (q : Network.Query P) :
    Network.Reply P × Replay P.Message :=
  ((wireStep tape (Ideal.readiness s.ideal) s.phase q).1, s.deliver q)

/-- Every admitted wire command agrees with the ideal-only replica interpreter,
including delivery attempts before either input and all reads after release. -/
theorem wire_ideal (tape : Packets P) (s : Replay P.Message) (q : Network.Query P) :
    simulateNetwork tape s.phase q s.ideal =
      ((s.wire tape q).1, (s.wire tape q).2.phase, (s.wire tape q).2.ideal) := by
  rw [simulateNetwork_status]
  cases q <;> cases s <;>
    simp only [wire, deliver, phase, wireStep, ideal, offer, choice, Ideal.readiness, Ideal.scheduleStep,
      offered, started, ready] <;>
    (try rfl) <;>
    split <;> rfl

end Replay

section Concrete

open Replay

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P)

@[expose] def realPackets (b : Bool) (l r : P.Message) : Packets P where
  addresses := Real.addresses P ρ b
  challenge := Real.challengeCiphertexts P (Real.addresses P ρ b) σ
  proof := Real.proofFor P (Real.addresses P ρ b) σ
  echo := σ.challenge
  payloads := Real.messageCiphertexts P (Real.addresses P ρ b) σ (Ideal.select l r)

@[expose] def replayPackets (default : P.Message) (s : Replay P.Message) : Packets P :=
  let (l,r) := s.offer.getD (default,default)
  realPackets ρ σ (s.choice.getD false) l r

/-- Reconstruct the native party tapes, phases, send logs, FIFO cursors and
buffered output on the successful prefix. -/
@[expose] def Replay.real (s : Replay P.Message) : Network.State P :=
  let initial := Network.initial (ρ,σ)
  match s with
  | .waiting m => { initial with sender := .waitAddresses (offeredBranches m) }
  | .first b m =>
    let t := Real.addresses P ρ b
    { initial with
      sender := .waitAddresses (offeredBranches m)
      receiver := .waitChallenge b t
      fromReceiver := #[.addresses t] }
  | .second b m =>
    let t := Real.addresses P ρ b
    { initial with
      sender := .waitEcho t (offeredBranches m)
      receiver := .waitChallenge b t
      fromReceiver := #[.addresses t]
      nextToSender := 1
      fromSender := #[.packet (.challenge (Real.challengeCiphertexts P t σ) (Real.proofFor P t σ))] }
  | .third b m =>
    let t := Real.addresses P ρ b
    { initial with
      sender := .waitEcho t (offeredBranches m)
      receiver := .waitPayloads b
      fromReceiver := #[.addresses t, .echo σ.challenge]
      nextToSender := 1
      nextToReceiver := 1
      fromSender := #[.packet (.challenge (Real.challengeCiphertexts P t σ) (Real.proofFor P t σ))] }
  | .fourth b m =>
    let t := Real.addresses P ρ b
    let challenge := Network.SenderWire.packet (.challenge (Real.challengeCiphertexts P t σ) (Real.proofFor P t σ))
    let (sender, log) := match m with
      | none => (Real.SenderState.waitOffer t, #[challenge])
      | some (l,r) => (.closed, #[challenge, .packet (.payloads (Real.messageCiphertexts P t σ (Ideal.select l r)))])
    { initial with
      sender := sender
      receiver := .waitPayloads b
      fromReceiver := #[.addresses t, .echo σ.challenge]
      nextToSender := 2
      nextToReceiver := 1
      fromSender := log }
  | .finished b l r polled =>
    let t := Real.addresses P ρ b
    { initial with
      sender := .closed
      receiver := .closed
      fromReceiver := #[.addresses t, .echo σ.challenge]
      nextToSender := 2
      nextToReceiver := 2
      fromSender := #[.packet (.challenge (Real.challengeCiphertexts P t σ) (Real.proofFor P t σ)),
        .packet (.payloads (Real.messageCiphertexts P t σ (Ideal.select l r)))]
      output := if polled then none else some (.received (Ideal.select l r b)) }

omit [DecidableEq K] [DecidableEq P.Challenge] in
@[simp] theorem real_waiting : Replay.real ρ σ (.waiting none) = Network.initial (ρ,σ) := rfl

theorem party_real (distinct : ∀ b, Real.addresses P ρ b false ≠ Real.addresses P ρ b true)
    (s : Replay P.Message) (i : Fin 2) (x : Ideal.Input P.Message) :
    Network.partyStep ∅ i x (s.real ρ σ) = Prod.map id (Replay.real ρ σ) (s.party i x) := by
  rcases s with m | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,l,r,polled⟩
  all_goals first | (rcases m with _ | ⟨l,r⟩) | cases polled
  all_goals fin_cases i <;> cases x <;>
    simp [Network.partyStep, Replay.real, Replay.party, Network.initial, Network.senderActivate,
      Network.receiverActivate, Real.senderStep.eq_def, Real.receiverStep.eq_def, distinct, offeredBranches]

omit [DecidableEq K] [DecidableEq P.Challenge] in
theorem real_echo (correct : Real.Correct P) (b : Bool) :
    P.decC ρ.secret (Real.challengeCiphertexts P (Real.addresses P ρ b) σ b) = σ.challenge := by
  simp [Real.challengeCiphertexts.eq_def, Real.chosen_key, correct.decryptChallenge]

omit [DecidableEq K] [DecidableEq P.Challenge] in
theorem real_payload (correct : Real.Correct P) (b : Bool) (l r : P.Message) :
    P.decM ρ.secret (Real.messageCiphertexts P (Real.addresses P ρ b) σ (Ideal.select l r) b) =
      Ideal.select l r b := by
  simp [Real.messageCiphertexts.eq_def, Real.chosen_key, correct.decryptMessage]

/-- Correctness at both possible first-flight orientations of the actual tapes. -/
structure CorrectTape : Prop where
  complete : ∀ b, let t := Real.addresses P ρ b
    P.verify t (Real.keys P t) (Real.challengeCiphertexts P t σ) (Real.proofFor P t σ) = true
  echo : ∀ b,
    P.decC ρ.secret (Real.challengeCiphertexts P (Real.addresses P ρ b) σ b) = σ.challenge
  payload : ∀ b l r,
    P.decM ρ.secret (Real.messageCiphertexts P (Real.addresses P ρ b) σ (Ideal.select l r) b) =
      Ideal.select l r b

omit [DecidableEq K] [DecidableEq P.Challenge] in
theorem CorrectTape.ofCorrect (correct : Real.Correct P) : CorrectTape ρ σ :=
  ⟨fun _ => correct.complete _ σ, real_echo ρ σ correct, real_payload ρ σ correct⟩

theorem wire_real_of_tape (distinct : ∀ b, Real.addresses P ρ b false ≠ Real.addresses P ρ b true)
    (correct : CorrectTape ρ σ) (default : P.Message) (s : Replay P.Message) (q : Network.Query P) :
    Network.netStep ∅ q (s.real ρ σ) =
      Prod.map id (Replay.real ρ σ) (s.wire (replayPackets ρ σ default s) q) := by
  rcases s with m | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,l,r,polled⟩
  all_goals first | (rcases m with _ | ⟨l,r⟩) | cases polled
  all_goals
    cases q with
    | readSender i | readReceiver i =>
      rcases i with _ | _ | i <;>
        rfl
    | deliverToSender | deliverToReceiver =>
      simp [Network.netStep, Network.deliverToSender, Network.deliverToReceiver, Network.senderActivate,
          Network.receiverActivate, Network.initial, Replay.real, Replay.wire, Replay.deliver, wireStep, Replay.phase,
          Replay.ideal, Replay.choice, Replay.offer, Ideal.readiness, started, ready, offered,
          offeredBranches, Real.receiverStep.eq_def, Real.senderStep.eq_def, distinct, correct.complete,
          correct.echo, correct.payload]
    | injectSender msg | injectReceiver msg => rfl

theorem wire_real (distinct : ∀ b, Real.addresses P ρ b false ≠ Real.addresses P ρ b true)
    (correct : Real.Correct P) (default : P.Message) (s : Replay P.Message) (q : Network.Query P) :
    Network.netStep ∅ q (s.real ρ σ) =
      Prod.map id (Replay.real ρ σ) (s.wire (replayPackets ρ σ default s) q) :=
  wire_real_of_tape ρ σ distinct (CorrectTape.ofCorrect ρ σ correct) default s q

end Concrete

end EchoOT.HonestSimulation
