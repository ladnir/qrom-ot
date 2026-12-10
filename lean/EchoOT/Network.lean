module

public import EchoOT.Ideal
public import EchoOT.Real
import all EchoOT.Real

/-!
# Authenticated delivery of one Echo OT

Party 0 is the sender. Party 1 is the receiver. The network keeps a public,
append-only send log in each direction and a private delivery cursor for each
log. A network query may read any logged packet or deliver the next packet.
The scheduler can delay forever. A statically corrupted endpoint is controlled
by the adversary, who can append its outgoing packets and examine its incoming
traffic. The UC corruption router controls access to each party port.
-/

public section

namespace EchoOT.Network

open Cslib Cslib.Crypto.Protocols.UC

variable {K : Type} {P : Real.Primitives K}

inductive SenderWire (P : Real.Primitives K) where
  | packet (msg : Real.FromSender P)
  | abort

inductive Query (P : Real.Primitives K) where
  | readSender (index : Nat)
  | readReceiver (index : Nat)
  | deliverToSender
  | deliverToReceiver
  | injectSender (msg : Real.FromSender P)
  | injectReceiver (msg : Real.FromReceiver P)

inductive Reply (P : Real.Primitives K) where
  | senderPacket (value : Option (SenderWire P))
  | receiverPacket (value : Option (Real.FromReceiver P))
  | ok
  | unavailable
  | denied

structure State (P : Real.Primitives K) where
  receiverTape : Real.ReceiverTape P
  senderTape : Real.SenderTape P
  sender : Real.SenderState P := .waitAddresses none
  receiver : Real.ReceiverState P := .waitChoice
  fromSender : Array (SenderWire P) := #[]
  fromReceiver : Array (Real.FromReceiver P) := #[]
  nextToSender : Nat := 0
  nextToReceiver : Nat := 0
  senderAborted : Bool := false
  output : Option (Ideal.Output P.Message) := none

@[expose] def initial (tapes : Real.ReceiverTape P × Real.SenderTape P) : State P :=
  {receiverTape := tapes.1, senderTape := tapes.2}

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]

def senderActivate (event : Real.SenderEvent P) (s : State P) : State P :=
  let (action, next) := Real.senderStep P s.senderTape s.sender event
  let s := {s with sender := next}
  match action with
  | .send packet => {s with fromSender := s.fromSender.push (.packet packet)}
  | .abort => {s with fromSender := s.fromSender.push .abort, senderAborted := true}
  | .idle => s

def receiverActivate (event : Real.ReceiverEvent P) (s : State P) : State P :=
  let (action, next) := Real.receiverStep P s.receiverTape s.receiver event
  let s := {s with receiver := next}
  match action with
  | .send packet => {s with fromReceiver := s.fromReceiver.push packet}
  | .deliver m => {s with output := some (.received m)}
  | .abort => {s with output := some .aborted}
  | .idle => s

/-- A corrupt sender can enqueue one explicit abort and then cannot enqueue
further packets. The receiver can consume this notice after activation. -/
def corruptAbort (s : State P) : State P :=
  if s.senderAborted then s else
    {s with senderAborted := true, fromSender := s.fromSender.push .abort}

def partyStep (C : Finset (Fin 2)) (i : Fin 2) (x : Ideal.Input P.Message) (s : State P) :
    Option (Ideal.Output P.Message) × State P :=
  if i = 0 then
    match x with
    | .offer l r =>
      (none, if 0 ∈ C then s else senderActivate (.offer (fun b => Ideal.select l r b)) s)
    | .abort => (none, if 0 ∈ C then corruptAbort s else s)
    | _ => (none, s)
  else
    match x with
    | .choose b => (none, if 1 ∈ C then s else receiverActivate (.choose b) s)
    | .poll => (s.output, {s with output := none})
    | _ => (none, s)

def deliverToSender (C : Finset (Fin 2)) (s : State P) : Reply P × State P :=
  match s.fromReceiver[s.nextToSender]? with
  | none => (.unavailable, s)
  | some msg =>
    let s := {s with nextToSender := s.nextToSender + 1}
    (.ok, if 0 ∈ C then s else senderActivate (.incoming msg) s)

def deliverToReceiver (C : Finset (Fin 2)) (s : State P) : Reply P × State P :=
  match s.fromSender[s.nextToReceiver]? with
  | none => (.unavailable, s)
  | some msg =>
    let next := {s with nextToReceiver := s.nextToReceiver + 1}
    if 1 ∈ C then (.ok, next) else
      match s.receiver with
      | .waitChoice => (.unavailable, s)
      | _ =>
        let event := match msg with
          | .packet data => .incoming data
          | .abort => .failure
        (.ok, receiverActivate event next)

def netStep (C : Finset (Fin 2)) (q : Query P) (s : State P) : Reply P × State P :=
  match q with
  | .readSender i => (.senderPacket (s.fromSender[i]?), s)
  | .readReceiver i => (.receiverPacket (s.fromReceiver[i]?), s)
  | .deliverToSender => deliverToSender C s
  | .deliverToReceiver => deliverToReceiver C s
  | .injectSender msg =>
    if 0 ∉ C then (.denied, s)
    else if s.senderAborted then (.unavailable, s)
    else (.ok, {s with fromSender := s.fromSender.push (.packet msg)})
  | .injectReceiver msg =>
    if 1 ∉ C then (.denied, s)
    else (.ok, {s with fromReceiver := s.fromReceiver.push msg})

/-- The caller supplies the joint sampler of independent private tapes for
the chosen instantiation. The oracle and public parameters are fixed in `P`. -/
@[expose] def protocol (P : Real.Primitives K) [DecidableEq P.Challenge]
    (draw : Nat → ProbComp (Real.ReceiverTape P × Real.SenderTape P)) :
    Protocol 2 (Ideal.Input P.Message) (Ideal.Output P.Message) (Query P) (Reply P) :=
  fun κ C => {
    State := State P
    init := initial <$> draw κ
    handle
      | .inl (i, x) => fun s => pure (partyStep C i x s)
      | .inr q => fun s => pure (netStep C q s) }

variable (draw : Nat → ProbComp (Real.ReceiverTape P × Real.SenderTape P))

/-- At the native machine's network port, an attempt to write either honest
role's log gets a denial and leaves the entire machine state unchanged. -/
theorem honest_sender_authentication (κ : Nat) (C : Finset (Fin 2)) (honest : (0 : Fin 2) ∉ C)
    (msg : Real.FromSender P) (s : State P) :
    ((protocol P draw κ C).handle (.inr (.injectSender msg))).run s = pure (.denied, s) := by
  simp [protocol, netStep, honest, StateT.run]

theorem honest_receiver_authentication (κ : Nat) (C : Finset (Fin 2)) (honest : (1 : Fin 2) ∉ C)
    (msg : Real.FromReceiver P) (s : State P) :
    ((protocol P draw κ C).handle (.inr (.injectReceiver msg))).run s = pure (.denied, s) := by
  simp [protocol, netStep, honest, StateT.run]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
theorem corrupt_abort_once (s : State P) : corruptAbort (corruptAbort s) = corruptAbort s := by
  cases h : s.senderAborted <;> simp [corruptAbort, h]

theorem poll_exactly_once (C : Finset (Fin 2)) (s : State P) :
    (partyStep C 1 .poll s).1 = s.output ∧
      (partyStep C 1 .poll (partyStep C 1 .poll s).2).1 = none := by
  simp [partyStep]

/-- An abort from a corrupt sender may precede the receiver's choice. An
early delivery attempt leaves the notice queued, and polling reveals nothing
until the receiver starts and the notice is delivered. -/
theorem queued_abort_delivery (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (b : Bool)
    (usable : Real.addresses P ρ b false ≠ Real.addresses P ρ b true) :
    let C : Finset (Fin 2) := {0}
    let queued := (partyStep C 0 .abort (initial (ρ, σ))).2
    let started := (partyStep C 1 (.choose b) queued).2
    let delivered := (netStep C .deliverToReceiver started).2
    netStep C .deliverToReceiver queued = (.unavailable, queued) ∧
      (partyStep C 1 .poll queued).1 = none ∧
      (partyStep C 1 .poll delivered).1 = some .aborted ∧
      (partyStep C 1 .poll (partyStep C 1 .poll delivered).2).1 = none := by
  simp [partyStep, corruptAbort, initial, netStep, deliverToReceiver, receiverActivate,
    Real.receiverStep.eq_def, usable]

omit [DecidableEq P.Challenge] in
/-- The honest receiver closes when it produces an output. Further endpoint
activations cannot overwrite the value while it is waiting for a poll. -/
theorem closed_receiver_preserves_output (s : State P) (closed : s.receiver = .closed)
    (e : Real.ReceiverEvent P) : (receiverActivate e s).output = s.output := by
  simp [receiverActivate, Real.receiverStep.eq_1, closed]

/-- Select a branch, deliver three flights, supply the sender's inputs, then
deliver the last flight and poll. All calls use the native machine's handlers. -/
def honestSchedule (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (b : Bool) (l r : P.Message) :
    Option (Ideal.Output P.Message) :=
  let s := (partyStep ∅ 1 (.choose b) (initial (ρ, σ))).2
  let s := (netStep ∅ .deliverToSender s).2
  let s := (netStep ∅ .deliverToReceiver s).2
  let s := (netStep ∅ .deliverToSender s).2
  let s := (partyStep ∅ 0 (.offer l r) s).2
  let s := (netStep ∅ .deliverToReceiver s).2
  (partyStep ∅ 1 .poll s).1

theorem honest_scheduled_delivery (correct : Real.Correct P) (ρ : Real.ReceiverTape P)
    (σ : Real.SenderTape P) (b : Bool) (l r : P.Message)
    (usable : Real.addresses P ρ b false ≠ Real.addresses P ρ b true) :
    honestSchedule ρ σ b l r = some (.received (Ideal.select l r b)) := by
  have echo : P.decC ρ.secret (Real.challengeCiphertexts P (Real.addresses P ρ b) σ b) =
      σ.challenge := by
    simp [Real.challengeCiphertexts.eq_def, Real.chosen_key, correct.decryptChallenge]
  have message : ∀ m, P.decM ρ.secret (Real.messageCiphertexts P (Real.addresses P ρ b) σ m b) =
      m b := by
    intro m
    simp [Real.messageCiphertexts.eq_def, Real.chosen_key, correct.decryptMessage]
  simp [honestSchedule, partyStep, netStep, deliverToSender, deliverToReceiver, initial,
    receiverActivate, senderActivate, Real.receiverStep.eq_def, Real.senderStep.eq_def, usable,
    correct.complete, echo, message]

end EchoOT.Network
