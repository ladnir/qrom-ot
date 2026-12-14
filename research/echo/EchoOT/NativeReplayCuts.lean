module

public import EchoOT.NativeReplayMeasured
public import EchoOT.NativeReplayReadout
public import EchoOT.SenderProgramming
import all EchoOT.LocalUC
import all EchoOT.Execution
import all EchoOT.Network
import all EchoOT.Real

/-!
# First-flight cuts at the real Echo OT ports

The corrupt-sender cut is the honest receiver's measured choice. The
corrupt-receiver cut is delivery of a queued address packet to the honest
sender. The latter occurs after scheduling is measured and before either
key is reconstructed. Earlier attempts to deliver an empty queue and
commands at the wrong phase continue with ordinary routing.
-/

public section

namespace EchoOT.NativeReplay

open LocalUC Cslib

variable {O : Oracle} (I : Instance O) (n : ℕ) (p : I.Public n) (H : O.Table n)

abbrev RealState := Network.State ((I.routines n p).bind H)

abbrev RealCursor := Cursor O n (RealState I n p H)

/-- The actual first honest choice in the corrupt-sender execution. -/
@[expose] def honestChoice (s : RealCursor I n p H) : Request → Option Bool
  | .environment (.party i w) =>
    if i = 1 then
      match s.endpoint.receiver, (I.partyInput n p).decode w with
      | .waitChoice, some (.choose b) => some b
      | _, _ => none
    else none
  | _ => none

/-- The first address packet actually delivered to the honest sender.
The offer, if already present, remains private endpoint state. -/
@[expose] def deliveredAddresses (s : RealCursor I n p H) :
    Request → Option (Real.Branches (I.K n))
  | .side (.schedule w) =>
    match (I.realQuery n p).decode w, s.endpoint.sender, s.endpoint.fromReceiver[s.endpoint.nextToSender]? with
    | some .deliverToSender, .waitAddresses _, some (.addresses t) => some t
    | _, _, _ => none
  | _ => none

section Histories

open Cslib.Quantum

variable (Z A : Controller O) {R : Type} [Fintype R]
variable (s : RealCursor I n p H)

/-- All transcripts up to the first honest choice, together with branches
that terminate before any choice. -/
noncomputable def choicePrefix : Tree (Joint Z A n R) (Leaf O n (RealState I n p H)) :=
  compileMeasured Z A (I.real n {0} p H) (I.publicWord n {0} p)
    (fun t q => (honestChoice I n p H t q).isSome) s

/-- All transcripts up to the first address delivery, together with
branches that terminate without a delivered address packet. -/
noncomputable def addressesPrefix : Tree (Joint Z A n R) (Leaf O n (RealState I n p H)) :=
  compileMeasured Z A (I.real n {1} p H) (I.publicWord n {1} p)
    (fun t q => (deliveredAddresses I n p H t q).isSome) s

theorem choicePrefix_score (v : World Z A (R := R) n) :
    (choicePrefix (R := R) I n p H Z A s).score (native Z A (I.real n {0} p H) (I.publicWord n {0} p)) v =
      LocalUC.accept Z A (I.real n {0} p H) (I.publicWord n {0} p) s v :=
  compileMeasured_native Z A (I.real n {0} p H) _ _ s v

theorem addressesPrefix_score (v : World Z A (R := R) n) :
    (addressesPrefix (R := R) I n p H Z A s).score (native Z A (I.real n {1} p H) (I.publicWord n {1} p)) v =
      LocalUC.accept Z A (I.real n {1} p H) (I.publicWord n {1} p) s v :=
  compileMeasured_native Z A (I.real n {1} p H) _ _ s v

/-- Every pending history carries a decodable choice and a live owner. -/
theorem choicePrefix_issued (h : (choicePrefix (R := R) I n p H Z A s).History)
    {t : RealCursor I n p H} {q : Request}
    (leaf : (choicePrefix (R := R) I n p H Z A s).result h = .pending t q) :
    (∃ b, honestChoice I n p H t q = some b) ∧ q.live t := by
  have good := (choicePrefix I n p H Z A s).every_result
    (compileMeasured_valid Z A (I.real n {0} p H) _
      (fun t q => (honestChoice I n p H t q).isSome) s) h
  rw [leaf] at good
  obtain ⟨cut,live⟩ := good
  exact ⟨Option.isSome_iff_exists.mp cut, live⟩

/-- Every pending history carries a packet still at the head of the
incoming queue and a live scheduler activation. -/
theorem addressesPrefix_issued (h : (addressesPrefix (R := R) I n p H Z A s).History)
    {t : RealCursor I n p H} {q : Request}
    (leaf : (addressesPrefix (R := R) I n p H Z A s).result h = .pending t q) :
    (∃ addresses, deliveredAddresses I n p H t q = some addresses) ∧ q.live t := by
  have good := (addressesPrefix I n p H Z A s).every_result
    (compileMeasured_valid Z A (I.real n {1} p H) _
      (fun t q => (deliveredAddresses I n p H t q).isSome) s) h
  rw [leaf] at good
  obtain ⟨cut,live⟩ := good
  exact ⟨Option.isSome_iff_exists.mp cut, live⟩

end Histories

/-- The corruption set is fixed at sender zero for this phase. Filling the
cut gives the native first flight and the same clocks and mailbox as an
ordinary party command. -/
theorem route_honestChoice (s : RealCursor I n p H) (q : Request) (b : Bool)
    (chosen : honestChoice I n p H s q = some b) :
    let P := (I.routines n p).bind H
    letI := I.group n
    letI := I.eqKey n
    let a := s.endpoint.receiverTape.opposite
    let t := P.normalKey s.endpoint.receiverTape.secret s.endpoint.receiverTape.error - P.H a
    q.route (I.real n {0} p H) s = .resume
      { s with
        endpoint := SenderProgramming.resumeFlight s.endpoint (SenderProgramming.flight (some b) a t)
        envLeft := s.envLeft - 1
        mail := .reply [] } := by
  let := I.group n
  let := I.eqKey n
  let : DecidableEq ((I.routines n p).bind H).Challenge := I.eqChallenge n p
  cases q with
  | side q => simp [honestChoice] at chosen
  | environment q =>
    cases q with
    | output | send | invalid => simp [honestChoice] at chosen
    | party i w =>
      by_cases who : i = 1
      · subst i
        cases phase : s.endpoint.receiver <;> cases decoded : (I.partyInput n p).decode w <;>
          simp [honestChoice, phase, decoded] at chosen
        rename_i input
        cases input with
        | offer | poll | abort => simp at chosen
        | choose c =>
          cases chosen
          simp only [Request.route, envStep, routeWord, Instance.real, decoded, call, acknowledge,
            OracleRoutines.command, OracleRoutines.reply, Execution.real, Execution.route, Network.partyStep,
            show (1 : Fin 2) ≠ 0 by decide, Finset.mem_singleton, ↓reduceIte, Prod.map,
            Network.receiverActivate, phase, SenderProgramming.receiver_choose]
          by_cases collision :
            ((I.routines n p).bind H).normalKey s.endpoint.receiverTape.secret s.endpoint.receiverTape.error -
              ((I.routines n p).bind H).H s.endpoint.receiverTape.opposite = s.endpoint.receiverTape.opposite <;>
            simp only [SenderProgramming.flight, SenderProgramming.resumeFlight, collision, ↓reduceIte] <;> rfl
      · simp [honestChoice, who] at chosen

/-- A delivered first address packet consumes exactly one FIFO cell and
one scheduled side activation. The same challenge packet and any held
offer arise through the actual native party state machine. -/
theorem route_deliveredAddresses (s : RealCursor I n p H) (q : Request)
    (t : Real.Branches (I.K n)) (issued : deliveredAddresses I n p H s q = some t) :
    letI := I.group n
    letI := I.eqKey n
    let P := (I.routines n p).bind H
    letI : DecidableEq P.Challenge := I.eqChallenge n p
    q.route (I.real n {1} p H) s = .resume
      { s with
        endpoint := Network.senderActivate (P := P) (.incoming (.addresses t))
          {s.endpoint with nextToSender := s.endpoint.nextToSender + 1}
        sideLeft := s.sideLeft - 1
        mail := .reply (true :: (I.realReply n p).encode .ok) } := by
  let := I.group n
  let := I.eqKey n
  let : DecidableEq ((I.routines n p).bind H).Challenge := I.eqChallenge n p
  cases q with
  | environment q => simp [deliveredAddresses] at issued
  | side q =>
    cases q with
    | send | party | program | halt | invalid => simp [deliveredAddresses] at issued
    | schedule w =>
      cases decoded : (I.realQuery n p).decode w with
      | none => simp [deliveredAddresses, decoded] at issued
      | some d =>
        cases d <;> simp [deliveredAddresses, decoded] at issued
        cases phase : s.endpoint.sender <;> simp [phase] at issued
        cases packet : s.endpoint.fromReceiver[s.endpoint.nextToSender]? with
        | none => simp [packet] at issued
        | some msg =>
          cases msg <;> simp [packet] at issued
          cases issued
          simp [Request.route, sideStep, Instance.real, decoded, call, acknowledge,
            OracleRoutines.command, OracleRoutines.realQuery, OracleRoutines.reply, OracleRoutines.realReply,
            Execution.real, Execution.route, Network.netStep, Network.deliverToSender, packet, encodeReply,
            show (0 : Fin 2) ≠ 1 by decide, Prod.map]

/-- Finish the one address-delivery activation with the supplied confirmation.
The next scheduled activation receives the ordinary acknowledgement. -/
@[expose] def installConfirmation (s : RealCursor I n p H)
    (offer : Option (Real.Branches (I.primitives n p).Message)) (t : Real.Branches (I.K n))
    (c : Real.Branches (I.primitives n p).ChallengeCipher) (π : (I.primitives n p).Proof) :
    RealCursor I n p H :=
  { s with
    endpoint := { s.endpoint with
      nextToSender := s.endpoint.nextToSender + 1
      sender := .waitEcho t offer
      fromSender := s.endpoint.fromSender.push (.packet (.challenge c π)) }
    sideLeft := s.sideLeft - 1
    mail := .reply (true :: (I.realReply n p).encode .ok) }

theorem route_deliveredAddresses_confirmation (s : RealCursor I n p H) (q : Request)
    (t : Real.Branches (I.K n)) (offer : Option (Real.Branches (I.primitives n p).Message))
    (issued : deliveredAddresses I n p H s q = some t)
    (phase : s.endpoint.sender = .waitAddresses offer) (distinct : t false ≠ t true) :
    letI := I.group n
    letI := I.eqKey n
    let P := (I.routines n p).bind H
    q.route (I.real n {1} p H) s = .resume
      (installConfirmation I n p H s offer t
        (Real.challengeCiphertexts P t s.endpoint.senderTape) (Real.proofFor P t s.endpoint.senderTape)) := by
  rw [route_deliveredAddresses I n p H s q t issued]
  cases offer with
  | none =>
    simp [installConfirmation, Network.senderActivate, phase, Real.senderStep, distinct]
    rfl
  | some held =>
    simp [installConfirmation, Network.senderActivate, phase, Real.senderStep, distinct]

theorem route_deliveredAddresses_collision (s : RealCursor I n p H) (q : Request)
    (t : Real.Branches (I.K n)) (offer : Option (Real.Branches (I.primitives n p).Message))
    (issued : deliveredAddresses I n p H s q = some t)
    (phase : s.endpoint.sender = .waitAddresses offer) (collision : t false = t true) :
    q.route (I.real n {1} p H) s = .resume
      { s with
        endpoint := {s.endpoint with
          nextToSender := s.endpoint.nextToSender + 1
          sender := .closed
          fromSender := s.endpoint.fromSender.push .abort
          senderAborted := true }
        sideLeft := s.sideLeft - 1
        mail := .reply (true :: (I.realReply n p).encode .ok) } := by
  rw [route_deliveredAddresses I n p H s q t issued]
  cases offer <;> simp [Network.senderActivate, phase, Real.senderStep, collision]

section Rebind

variable {K : Type} {P : Real.Primitives K} (Q : OracleRoutines O n P)
variable (G : O.Table n)

@[expose] def rebindSender : Real.SenderState (Q.bind H) → Real.SenderState (Q.bind G)
  | .waitAddresses offer => .waitAddresses offer
  | .waitEcho t offer => .waitEcho t offer
  | .waitOffer t => .waitOffer t
  | .closed => .closed

@[expose] def rebindReceiver : Real.ReceiverState (Q.bind H) → Real.ReceiverState (Q.bind G)
  | .waitChoice => .waitChoice
  | .waitChallenge b t => .waitChallenge b t
  | .waitPayloads b => .waitPayloads b
  | .closed => .closed

@[expose] def rebindFromSender : Real.FromSender (Q.bind H) → Real.FromSender (Q.bind G)
  | .challenge c π => .challenge c π
  | .payloads c => .payloads c

@[expose] def rebindFromReceiver : Real.FromReceiver (Q.bind H) → Real.FromReceiver (Q.bind G)
  | .addresses t => .addresses t
  | .echo x => .echo x

@[expose] def rebindWire : Network.SenderWire (Q.bind H) → Network.SenderWire (Q.bind G)
  | .packet f => .packet (rebindFromSender n H Q G f)
  | .abort => .abort

/-- Changing the current table at a proof cut retains the queues, counters,
states and tapes, and retypes them for the new backend. Each previously
emitted packet keeps its ciphertext and proof. -/
@[expose] def rebindNetwork (s : Network.State (Q.bind H)) : Network.State (Q.bind G) where
  receiverTape := ⟨s.receiverTape.secret, s.receiverTape.error, s.receiverTape.opposite⟩
  senderTape := ⟨s.senderTape.challenge, s.senderTape.challengeCoins, s.senderTape.proofCoins,
    s.senderTape.messageCoins⟩
  sender := rebindSender n H Q G s.sender
  receiver := rebindReceiver n H Q G s.receiver
  fromSender := s.fromSender.map (rebindWire n H Q G)
  fromReceiver := s.fromReceiver.map (rebindFromReceiver n H Q G)
  nextToSender := s.nextToSender
  nextToReceiver := s.nextToReceiver
  senderAborted := s.senderAborted
  output := s.output

@[expose] def rebind (s : Cursor O n (Network.State (Q.bind H))) :
    Cursor O n (Network.State (Q.bind G)) where
  endpoint := rebindNetwork n H Q G s.endpoint
  table := G
  next := s.next
  mail := s.mail
  envLeft := s.envLeft
  sideLeft := s.sideLeft

@[simp] theorem rebind_rank (s : Cursor O n (Network.State (Q.bind H))) :
    (rebind n H Q G s).rank = s.rank := rfl

@[simp] theorem rebindNetwork_same (s : Network.State (Q.bind H)) :
    rebindNetwork n H Q H s = s := by
  have fromSender : rebindWire n H Q H = id := by
    funext q
    cases q with
    | abort => rfl
    | packet f => cases f <;> rfl
  have fromReceiver : rebindFromReceiver n H Q H = id := by
    funext q
    cases q <;> rfl
  have sender : rebindSender n H Q H s.sender = s.sender := by
    cases s.sender <;> rfl
  have receiver : rebindReceiver n H Q H s.receiver = s.receiver := by
    cases s.receiver <;> rfl
  simp [rebindNetwork, fromSender, fromReceiver, sender, receiver]

theorem rebind_same (s : Cursor O n (Network.State (Q.bind H))) (coherent : s.table = H) :
    rebind n H Q H s = s := by
  cases s
  simpa [rebind] using coherent.symm

end Rebind

end EchoOT.NativeReplay
