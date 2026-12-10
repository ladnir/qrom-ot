module

public import EchoOT.NativeImplementationReceiverNormalize
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverRoundResume
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.SenderBeforeChoice

/-!
# Split replay at the measured echo and offer

The replay and the receiver role use the same FIFO indices and outgoing
packets. An early offer is already registered in the ideal endpoint.
A late offer has the same effect after the role's deferred synchronization.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open ReceiverMachine ReceiverAfterChallenge

variable {K QA V SC : Type} (P : Real.Primitives K) (tape : Tape P SC) (zero : P.Message)

def idealOffer (offer : Option (Real.Branches P.Message)) : Ideal.State P.Message :=
  match offer with
  | none => Ideal.initial _ {1}
  | some m => (Ideal.inputStep 0 (.offer (m false) (m true)) (Ideal.initial _ {1})).2

def splitCipher (keys : Real.Branches K) (b : Bool) (offer : Real.Branches P.Message) :
    Real.Branches P.MessageCipher :=
  fun j => P.encM (keys j) (if j = b then offer b else zero) (tape.payloadCoins j)

theorem finish_split (s : State P) (keys : Real.Branches K) (b : Bool)
    (offer : Real.Branches P.Message) :
    ReceiverMachine.finish P tape zero s keys b (offer b) =
      {s with phase := .closed, fromSender :=
        s.fromSender.push (.packet (.payloads (splitCipher P tape zero keys b offer)))} := by
  have cipher :
      (fun j : Bool => P.encM (keys j)
        (if j then (SplitEcho.payloads b zero (offer b)).2 else (SplitEcho.payloads b zero (offer b)).1)
        (tape.payloadCoins j)) = splitCipher P tape zero keys b offer := by
    funext j
    cases b <;> cases j <;> rfl
  simp only [ReceiverMachine.finish, cipher]

def splitNotice [DecidableEq P.Challenge] (keys : Real.Branches K) (echo : P.Challenge)
    (offer : Option (Real.Branches P.Message)) : Notice P.MessageCipher :=
  match SplitEcho.extract (tape.echoes false) (tape.echoes true) echo with
  | none => .abort
  | some b => match offer with
    | none => .wait
    | some m => .send (splitCipher P tape zero keys b m)

structure SameQueues (s : St P) (x : State P) : Prop where
  sender : x.fromSender = s.outgoing.map (SenderBeforeChoice.unpack (P := P))
  receiver : x.fromReceiver = s.incoming.map (ReceiverBeforeFlight.unpack (P := P))
  toSender : x.nextToSender = s.nextSender
  toReceiver : x.nextToReceiver = s.nextReceiver

@[expose] def SamePhase (keys : Real.Branches K) (s : St P) (x : RoleState P) : Prop :=
  match s.phase with
  | .echo offer => x.1.phase = .echo keys ∧ x.2 = idealOffer P offer
  | .late => ∃ b, x.1.phase = .pending keys b ∧
      x.2 = (Ideal.inputStep 1 (.choose b) (Ideal.initial _ {1})).2
  | .closed => x.1.phase = .closed

@[expose] def Related (keys : Real.Branches K) (s : St P) (x : RoleState P) : Prop :=
  SameQueues P s x.1 ∧ SamePhase P keys s x

theorem SameQueues.advance {s : St P} {x : State P} (h : SameQueues P s x) :
    SameQueues P {s with nextSender := s.nextSender + 1} {x with nextToSender := x.nextToSender + 1} :=
  ⟨h.sender,h.receiver,congrArg (·+1) h.toSender,h.toReceiver⟩

theorem SameQueues.abort {s : St P} {x : State P} (h : SameQueues P s x) :
    SameQueues P (ReceiverAfterChallenge.abort s) (ReceiverMachine.abort P x) := by
  refine ⟨?_,h.receiver,h.toSender,h.toReceiver⟩
  change x.fromSender.push .abort = (s.outgoing.push none).map (SenderBeforeChoice.unpack (P := P))
  rw [h.sender, Array.map_push]
  rfl

theorem SameQueues.send {s : St P} {x : State P} (h : SameQueues P s x)
    (c : Real.Branches P.MessageCipher) :
    SameQueues P (install s (.send c)) {x with phase := .closed, fromSender := x.fromSender.push (.packet (.payloads c))} := by
  refine ⟨?_,h.receiver,h.toSender,h.toReceiver⟩
  change x.fromSender.push (.packet (.payloads c)) =
    (s.outgoing.push (some (.inr c))).map (SenderBeforeChoice.unpack (P := P))
  rw [h.sender, Array.map_push]
  rfl

theorem SameQueues.wait {s : St P} {x : State P} (h : SameQueues P s x)
    (keys : Real.Branches K) (b : Bool) :
    SameQueues P (install s .wait) {x with phase := .pending keys b} :=
  ⟨h.sender,h.receiver,h.toSender,h.toReceiver⟩

variable (scheme : ProofInterface.Scheme QA V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC)
  [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq QA]

/-- On the measured queued echo, the actual role and the split replay
agree on the FIFO, acknowledgment, table, and the installed continuation.
The echo branch uses uniqueness of the two sampled challenges. -/
theorem echo_install (H : ProofInterface.Tables K QA V) (keys : Real.Branches K) (s : St P)
    (x : RoleState P) (offer : Option (Real.Branches P.Message)) (echo : P.Challenge)
    (phase : s.phase = .echo offer) (queued : s.incoming[s.nextSender]? = some (.inr echo))
    (rel : Related P keys s x) :
    let ((reply,next),G,i) := (ReceiverMachine.netStep P scheme tape zero x.1 .deliverToSender).run H x.2
    reply = .ok ∧ G = H ∧ Related P keys
      (install {s with nextSender := s.nextSender+1} (splitNotice P tape zero keys echo offer)) (next,i) := by
  have phaseMatch := rel.2
  unfold SamePhase at phaseMatch
  rw [phase] at phaseMatch
  obtain ⟨active,ideal⟩ := phaseMatch
  have has : x.1.fromReceiver[x.1.nextToSender]? = some (.echo echo) := by
    rw [rel.1.receiver, rel.1.toSender, Array.getElem?_map, queued]
    rfl
  let advanced := {x.1 with nextToSender := x.1.nextToSender + 1}
  have shadow := rel.1.advance
  have net : (ReceiverMachine.netStep P scheme tape zero x.1 .deliverToSender).run H x.2 =
      let (next,G,i) := (ReceiverMachine.deliver P scheme tape zero advanced (.echo echo)).run H x.2
      ((.ok,next),G,i) := by
    rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind]
    simp [ReceiverMachine.sync,active,ReceiverMachine.Program.run,has,advanced,ReceiverMachine.Program.run_bind]
  rw [net, ideal]
  have advancePhase : advanced.phase = .echo keys := active
  cases unique : SplitEcho.extract (tape.echoes false) (tape.echoes true) echo with
  | none =>
    rw [ReceiverMachine.reject_echo P scheme tape zero advanced keys advancePhase echo unique H _]
    simp only [splitNotice, unique, true_and, Related, SamePhase, install, ReceiverAfterChallenge.abort,
      ReceiverMachine.abort]
    exact ⟨shadow.abort, trivial⟩
  | some b =>
    cases offer with
    | none =>
      simp only [idealOffer]
      rw [ReceiverMachine.echo_before_offer P scheme tape zero advanced keys advancePhase echo b unique H]
      simp only [splitNotice, unique, true_and, Related, SamePhase, install]
      exact ⟨SameQueues.wait P shadow keys b, b, rfl, rfl⟩
    | some m =>
      simp only [idealOffer]
      rw [ReceiverMachine.echo_after_offer P scheme tape zero advanced keys advancePhase echo b unique H
        (m false) (m true)]
      have select : Ideal.select (m false) (m true) b = m b := by cases b <;> rfl
      rw [select, finish_split P tape zero]
      simp only [splitNotice, unique, true_and, Related, SamePhase, install]
      exact ⟨SameQueues.send P shadow (splitCipher P tape zero keys b m), trivial⟩

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
/-- The late offer installs the same payload as the ideal role's next
private release and poll. This identity is used before the next network
command and leaves the live table unchanged. -/
theorem late_install (H : ProofInterface.Tables K QA V) (keys : Real.Branches K) (s : St P)
    (x : RoleState P) (offer : Real.Branches P.Message)
    (phase : s.phase = .late) (rel : Related P keys s x) :
    ∃ b, x.1.phase = .pending keys b ∧
      let ready := (Ideal.inputStep 0 (.offer (offer false) (offer true)) x.2).2
      let y := normalize P tape zero (x.1,ready)
      (ReceiverMachine.sync P tape zero x.1).run H ready = (y.1,H,y.2) ∧
      Related P keys (install s (.send (splitCipher P tape zero keys b offer))) y := by
  have phaseMatch := rel.2
  unfold SamePhase at phaseMatch
  rw [phase] at phaseMatch
  obtain ⟨b,active,ideal⟩ := phaseMatch
  refine ⟨b,active,?_,?_⟩
  · exact sync_normalize P tape zero H
      (x.1,(Ideal.inputStep 0 (.offer (offer false) (offer true)) x.2).2)
  · have ready : (Ideal.inputStep 0 (.offer (offer false) (offer true)) x.2).2 =
        Ideal.waitingForRelease {1} (offer false) (offer true) b := by rw [ideal]; rfl
    rw [ready]
    have ran := ReceiverMachine.sync_after_offer P tape zero x.1 keys b active
      (offer false) (offer true) H
    have sync := sync_normalize P tape zero H
      (x.1, Ideal.waitingForRelease {1} (offer false) (offer true) b)
    have this := congrArg Prod.fst (sync.symm.trans ran)
    have select : Ideal.select (offer false) (offer true) b = offer b := by cases b <;> rfl
    rw [select, finish_split P tape zero] at this
    unfold Related SamePhase
    rw [this]
    exact ⟨SameQueues.send P rel.1 (splitCipher P tape zero keys b offer), rfl⟩

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
theorem related_normalized (keys : Real.Branches K) (s : St P) (x : RoleState P)
    (rel : Related P keys s x) : normalize P tape zero x = x := by
  have ph := rel.2
  unfold SamePhase at ph
  cases stage : s.phase with
  | echo offer =>
    rw [stage] at ph
    simp [normalize,ph.1]
  | closed =>
    rw [stage] at ph
    simp [normalize,ph]
  | late =>
    rw [stage] at ph
    obtain ⟨b,phase,ideal⟩ := ph
    have before : Ideal.readiness x.2 = .receiverStarted := by rw [ideal]; rfl
    simp [normalize,phase,before]

/-- Without an echo boundary, the actual request returns the same network
reply and updates the same queues as the replay. Any private readiness
check leaves the normalized endpoint unchanged. -/
theorem network_step (H : ProofInterface.Tables K QA V) (keys : Real.Branches K) (s : St P)
    (x : RoleState P) (q : Network.Query P) (before : cut s (.network q) = none)
    (rel : Related P keys s x) :
    let ((reply,next),G,i) := (ReceiverMachine.netStep P scheme tape zero x.1 q).run H x.2
    let (r,t) := wire s q
    reply = r ∧ G = H ∧ Related P keys t (next,i) := by
  let x₀ := x.1
  have fixed := related_normalized P tape zero keys s x rel
  have ready : (ReceiverMachine.sync P tape zero x₀).run H x.2 = (x₀,H,x.2) := by
    rw [sync_normalize P tape zero H x, fixed]
  have queues := rel.1
  have outgoing (j : ℕ) : x₀.fromSender[j]? = s.outgoing[j]?.map (SenderBeforeChoice.unpack (P := P)) := by
    rw [queues.sender, Array.getElem?_map]
  have incoming (j : ℕ) : x₀.fromReceiver[j]? = s.incoming[j]?.map (ReceiverBeforeFlight.unpack (P := P)) := by
    rw [queues.receiver, Array.getElem?_map]
  unfold ReceiverMachine.netStep
  rw [ReceiverMachine.Program.run_bind, ready]
  cases q with
  | readSender j =>
    simp only [ReceiverMachine.Program.run, wire, outgoing, true_and]
    exact rel
  | readReceiver j =>
    simp only [ReceiverMachine.Program.run, wire, incoming, true_and]
    exact rel
  | injectSender packet =>
    exact ⟨rfl,rfl,rel⟩
  | injectReceiver packet =>
    refine ⟨rfl,rfl,⟨⟨queues.sender,?_,queues.toSender,queues.toReceiver⟩,rel.2⟩⟩
    change x₀.fromReceiver.push packet = (s.incoming.push _).map (ReceiverBeforeFlight.unpack (P := P))
    rw [queues.receiver,Array.map_push,ReceiverBeforeFlight.unpack_pack]
  | deliverToReceiver =>
    have get := outgoing x₀.nextToReceiver
    conv at get => rhs; rw [queues.toReceiver]
    by_cases has : s.nextReceiver < s.outgoing.size
    · rw [Array.getElem?_eq_getElem has] at get
      simp only [get, Option.map_some, ReceiverMachine.Program.run, wire, ite_eq_left has, true_and]
      exact ⟨⟨queues.sender,queues.receiver,queues.toSender,congrArg (·+1) queues.toReceiver⟩,rel.2⟩
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt has)] at get
      simp only [get, Option.map_none, ReceiverMachine.Program.run, wire, ite_eq_right has, true_and]
      exact rel
  | deliverToSender =>
    have get := incoming x₀.nextToSender
    conv at get => rhs; rw [queues.toSender]
    cases packet : s.incoming[s.nextSender]? with
    | none =>
      simp only [packet, Option.map_none] at get
      simp only [get, packet, ReceiverMachine.Program.run, wire, true_and]
      exact rel
    | some msg =>
      simp only [packet, Option.map_some] at get
      have ph := rel.2
      unfold SamePhase at ph
      let role := {x₀ with nextToSender := x₀.nextToSender + 1}
      let shadow := {s with nextSender := s.nextSender + 1}
      have queueNext : SameQueues P shadow role := queues.advance
      cases stage : s.phase with
      | closed =>
        rw [stage] at ph
        have roleClosed : x₀.phase = .closed := ph
        simp only [get, ReceiverMachine.Program.run_bind, ReceiverMachine.Program.run, wire, packet, stage]
        simp only [ReceiverMachine.deliver, roleClosed, ReceiverMachine.Program.run, true_and]
        exact ⟨⟨queueNext.sender,queueNext.receiver,queueNext.toSender,queueNext.toReceiver⟩, rfl⟩
      | late =>
        rw [stage] at ph
        obtain ⟨b,pending,_⟩ := ph
        have rolePending : x₀.phase = .pending keys b := pending
        simp only [get, ReceiverMachine.Program.run_bind, ReceiverMachine.Program.run, wire, packet, stage]
        cases msg <;> simp only [ReceiverMachine.deliver, rolePending, ReceiverBeforeFlight.unpack,
          ReceiverMachine.Program.run, true_and, Related, SamePhase, ReceiverAfterChallenge.abort] <;>
          exact ⟨queueNext.abort,rfl⟩
      | echo offer =>
        rw [stage] at ph
        have roleEcho : x₀.phase = .echo keys := ph.1
        cases msg with
        | inr value => simp [cut,stage,packet] at before
        | inl addresses =>
          simp only [get, ReceiverMachine.Program.run_bind, ReceiverMachine.Program.run, wire, packet, stage]
          simp only [ReceiverMachine.deliver, roleEcho, ReceiverBeforeFlight.unpack,
            ReceiverMachine.Program.run, true_and, Related, SamePhase, ReceiverAfterChallenge.abort]
          exact ⟨queueNext.abort,rfl⟩

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
/-- An ordinary honest-sender command has the same surrounding state effect.
A late offer is handled by the separate installation theorem. -/
theorem sender_step (keys : Real.Branches K) (s : St P) (x : RoleState P)
    (cmd : Ideal.Input P.Message) (before : cut s (.honestParty 0 cmd) = none)
    (rel : Related P keys s x) :
    Related P keys (party 0 cmd s).2 (senderInput P x cmd) := by
  have ph := rel.2
  unfold SamePhase at ph
  have stay : SameQueues P (party 0 cmd s).2 x.1 := by
    cases stage : s.phase <;> cases cmd <;>
      simp only [party,stage] <;>
      first | exact rel.1 | (split <;> exact ⟨rel.1.sender,rel.1.receiver,rel.1.toSender,rel.1.toReceiver⟩)
  refine ⟨stay,?_⟩
  unfold SamePhase
  cases stage : s.phase with
  | closed =>
    rw [stage] at ph
    cases cmd <;> simp only [party,stage,senderInput] <;> exact ph
  | late =>
    rw [stage] at ph
    obtain ⟨b,pending,ideal⟩ := ph
    cases cmd with
    | offer l r => simp [cut,stage] at before
    | choose | abort | poll =>
      simp only [party,stage,senderInput]
      exact ⟨b,pending, by rw [ideal]; rfl⟩
  | echo offer =>
    rw [stage] at ph
    obtain ⟨waiting,ideal⟩ := ph
    cases offer with
    | some m =>
      cases cmd <;> simp only [party,stage,senderInput] <;> exact ⟨waiting, by rw [ideal]; rfl⟩
    | none =>
      cases cmd with
      | choose | abort | poll =>
        simp only [party,stage,senderInput]
        exact ⟨waiting, by rw [ideal]; rfl⟩
      | offer l r =>
        simp only [party,stage,senderInput]
        exact ⟨waiting, by rw [ideal]; rfl⟩

end EchoOT.NativeImplementation.Receiver
