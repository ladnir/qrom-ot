module

public import EchoOT.NativeImplementationReceiverContinuation
public import EchoOT.NativeReceiverStart
import all EchoOT.NativeReceiverStart
import all EchoOT.NativeImplementationReceiverReplay
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.ReceiverRoundResume
import all EchoOT.ReceiverMachine
import all EchoOT.SenderBeforeChoice
import all EchoOT.Execution

/-! The receiver role publishes the simulated proof on the measured address
delivery, with the same FIFO and live table as the packed replay. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine NativeReplayScheduler

section Typed

variable {K Q V SC : Type} (P : Real.Primitives K)

/-- Before the first address delivery, the only honest input retained by
both models is the sender's first offer. -/
@[expose] def BeforeRelated (s : ReceiverBeforeFlight.St P) (x : RoleState P) : Prop :=
  x.1.fromReceiver = s.incoming.map (ReceiverBeforeFlight.unpack (P := P)) ∧
  x.1.fromSender = ReceiverBeforeFlight.notices P s ∧
  x.1.nextToSender = s.nextSender ∧ x.1.nextToReceiver = s.nextReceiver ∧
  match s.phase with
  | .waiting offer => x.1.phase = .addresses ∧ x.2 = idealOffer P offer
  | .closed => x.1.phase = .closed

theorem before_initial : BeforeRelated P {} ({},Ideal.initial P.Message {1}) := by
  simp [BeforeRelated,ReceiverBeforeFlight.notices,idealOffer]

variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC) (tape : ReceiverMachine.Tape P SC) (zero : P.Message)
  [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq Q]

/-- The live values used at delivery are the two cross-indexed MR19 reads. -/
@[expose] def addressKeys (H : ProofInterface.Tables K Q V) (t : Real.Branches K) : Real.Branches K :=
  fun b => t b + H.1 (t (!b))

@[expose] def addressCipher (H : ProofInterface.Tables K Q V) (t : Real.Branches K) :
    Real.Branches P.ChallengeCipher :=
  fun b => P.encC (addressKeys H t b) (tape.echoes b) (tape.challengeCoins b)

@[expose] def addressProof (H : ProofInterface.Tables K Q V) (t : Real.Branches K) :
    P.Proof × ProofInterface.Tables K Q V :=
  ProofInterface.simulateOn S H (t,addressKeys H t,addressCipher P tape H t) tape.proofCoins

theorem first_address (H : ProofInterface.Tables K Q V) (t : Real.Branches K)
    (s : ReceiverBeforeFlight.St P) (x : RoleState P) (offer : Option (Real.Branches P.Message))
    (related : BeforeRelated P s x) (waiting : s.phase = .waiting offer)
    (queued : s.incoming[s.nextSender]? = some (.inl t)) (distinct : t false ≠ t true) :
    let c := addressCipher P tape H t
    let proof := addressProof P S tape H t
    let ((answer,next),G,ideal) := (ReceiverMachine.netStep P S tape zero x.1 .deliverToSender).run H x.2
    answer = .ok ∧ G = proof.2 ∧
      Related P (addressKeys H t)
        { addresses := t, phase := .echo offer, incoming := s.incoming,
          outgoing := #[some (.inl (c,proof.1))], nextSender := s.nextSender+1,
          nextReceiver := s.nextReceiver, aborted := false }
        (next,ideal) := by
  have phase := related.2.2.2.2
  rw [waiting] at phase
  obtain ⟨atAddresses,ideal⟩ := phase
  have packet : x.1.fromReceiver[x.1.nextToSender]? = some (.addresses t) := by
    rw [related.1,related.2.2.1,Array.getElem?_map,queued]
    rfl
  have empty : x.1.fromSender = #[] := by simpa [ReceiverBeforeFlight.notices,waiting] using related.2.1
  let advanced := {x.1 with nextToSender := x.1.nextToSender+1}
  have delivery := ReceiverMachine.receive_addresses P S tape zero advanced atAddresses t distinct H x.2
  have ready : (ReceiverMachine.netStep P S tape zero x.1 .deliverToSender).run H x.2 =
      let (s,G,i) := (ReceiverMachine.deliver P S tape zero advanced (.addresses t)).run H x.2
      ((.ok,s),G,i) := by
    rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind]
    simp [ReceiverMachine.sync, atAddresses,ReceiverMachine.Program.run,packet,advanced,ReceiverMachine.Program.run_bind]
  rw [ready,delivery]
  refine ⟨rfl,rfl,⟨⟨?_,related.1,congrArg (·+1) related.2.2.1,related.2.2.2.1⟩,rfl,ideal⟩⟩
  apply Array.toList_inj.mp
  simp [advanced,empty,SenderBeforeChoice.unpack,addressProof]
  exact ⟨rfl,rfl⟩

theorem collision_address (H : ProofInterface.Tables K Q V) (t : Real.Branches K)
    (s : ReceiverBeforeFlight.St P) (x : RoleState P) (offer : Option (Real.Branches P.Message))
    (related : BeforeRelated P s x) (waiting : s.phase = .waiting offer)
    (queued : s.incoming[s.nextSender]? = some (.inl t)) (equal : t false = t true) :
    let ((answer,next),G,ideal) := (ReceiverMachine.netStep P S tape zero x.1 .deliverToSender).run H x.2
    answer = .ok ∧ G = H ∧
      Related P t
        { addresses := t, phase := .closed, incoming := s.incoming,
          outgoing := #[none], nextSender := s.nextSender+1, nextReceiver := s.nextReceiver, aborted := true }
        (next,ideal) := by
  have phase := related.2.2.2.2
  rw [waiting] at phase
  obtain ⟨atAddresses,_⟩ := phase
  have packet : x.1.fromReceiver[x.1.nextToSender]? = some (.addresses t) := by
    rw [related.1,related.2.2.1,Array.getElem?_map,queued]
    rfl
  have empty : x.1.fromSender = #[] := by simpa [ReceiverBeforeFlight.notices,waiting] using related.2.1
  rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind]
  simp only [ReceiverMachine.sync,atAddresses,ReceiverMachine.Program.run,packet,
    ReceiverMachine.Program.run_bind,ReceiverMachine.deliver,equal,ite_true,ReceiverMachine.abort]
  refine ⟨trivial,trivial,⟨⟨?_,related.1,congrArg (·+1) related.2.2.1,related.2.2.2.1⟩,rfl⟩⟩
  apply Array.toList_inj.mp
  simp [empty,SenderBeforeChoice.unpack]

/-- The ports before the first proof never modify the live oracle table.
A premature delivered echo aborts, and an empty FIFO leaves the role waiting. -/
theorem network_before (H : ProofInterface.Tables K Q V) (s : ReceiverBeforeFlight.St P)
    (x : RoleState P) (q : Network.Query P) (related : BeforeRelated P s x)
    (before : ReceiverBeforeFlight.cut s (.network q) = none) :
    let ((answer,next),G,ideal) := (ReceiverMachine.netStep P S tape zero x.1 q).run H x.2
    let expected := ReceiverBeforeFlight.wire s q
    answer = expected.1 ∧ G = H ∧ BeforeRelated P expected.2 (next,ideal) := by
  rcases related with ⟨fromR,fromS,toS,toR,phase⟩
  have synced : (ReceiverMachine.sync P tape zero x.1).run H x.2 = (x.1,H,x.2) := by
    cases h : s.phase with
    | waiting m => rw [h] at phase; simp [ReceiverMachine.sync,phase.1,ReceiverMachine.Program.run]
    | closed => rw [h] at phase; simp [ReceiverMachine.sync,phase,ReceiverMachine.Program.run]
  have queue (j : ℕ) : x.1.fromReceiver[j]? = s.incoming[j]?.map ReceiverBeforeFlight.unpack := by
    rw [fromR,Array.getElem?_map]
  rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind,synced]
  cases q with
  | readSender j => exact ⟨by rw [fromS]; rfl,rfl,⟨fromR,fromS,toS,toR,phase⟩⟩
  | readReceiver j => exact ⟨congrArg Network.Reply.receiverPacket (queue j),rfl,⟨fromR,fromS,toS,toR,phase⟩⟩
  | injectSender p => exact ⟨rfl,rfl,⟨fromR,fromS,toS,toR,phase⟩⟩
  | injectReceiver p =>
    refine ⟨rfl,rfl,⟨?_,fromS,toS,toR,phase⟩⟩
    simp only [ReceiverBeforeFlight.wire,Array.map_push,ReceiverBeforeFlight.unpack_pack,fromR]
  | deliverToReceiver =>
    simp only [ReceiverBeforeFlight.wire, toR, fromS]
    cases seen : (ReceiverBeforeFlight.notices P s)[s.nextReceiver]? with
    | none =>
      have absent := Nat.not_lt.mpr (Array.getElem?_eq_none_iff.mp seen)
      simp only [absent,ite_false,ReceiverMachine.Program.run]
      exact ⟨trivial,trivial,⟨fromR,fromS,toS,toR,phase⟩⟩
    | some packet =>
      have present : s.nextReceiver < (ReceiverBeforeFlight.notices P s).size := by
        by_contra h
        have absent : (ReceiverBeforeFlight.notices P s)[s.nextReceiver]? = none :=
          Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt h)
        rw [seen] at absent
        contradiction
      simp only [present,ite_true,ReceiverMachine.Program.run]
      exact ⟨trivial,trivial,⟨fromR,rfl,toS,rfl,phase⟩⟩
  | deliverToSender =>
    dsimp only
    rw [toS,queue]
    cases queued : s.incoming[s.nextSender]? with
    | none =>
      simp only [Option.map_none,ReceiverMachine.Program.run,ReceiverBeforeFlight.wire,queued]
      exact ⟨trivial,trivial,⟨fromR,fromS,toS,toR,phase⟩⟩
    | some packet =>
      cases ph : s.phase with
      | closed =>
        rw [ph] at phase
        simp only [Option.map_some, ReceiverMachine.deliver, phase,ReceiverMachine.Program.run_bind,
          ReceiverMachine.Program.run,ReceiverBeforeFlight.wire,queued]
        exact ⟨trivial,trivial,⟨fromR,by simpa [ReceiverBeforeFlight.notices,ph] using fromS,
          rfl,toR,rfl⟩⟩
      | waiting offer =>
        rw [ph] at phase
        cases packet with
        | inl t => simp [ReceiverBeforeFlight.cut,ReceiverBeforeFlight.issued,ph,queued] at before
        | inr echo =>
          simp only [Option.map_some,ReceiverBeforeFlight.unpack,ReceiverMachine.deliver,phase.1,
            ReceiverMachine.Program.run_bind,ReceiverMachine.Program.run,ReceiverBeforeFlight.wire,queued]
          refine ⟨trivial,trivial,⟨fromR,?_,rfl,toR,rfl⟩⟩
          simp [ReceiverMachine.abort,fromS,ReceiverBeforeFlight.notices,ph]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq Q] in
theorem sender_before (s : ReceiverBeforeFlight.St P) (x : RoleState P) (cmd : Ideal.Input P.Message)
    (related : BeforeRelated P s x) :
    BeforeRelated P (ReceiverBeforeFlight.party 0 cmd s).2 (senderInput P x cmd) := by
  rcases related with ⟨fromR,fromS,toS,toR,phase⟩
  cases ph : s.phase with
  | closed =>
    have state : x.1.phase = .closed := by simpa [ph] using phase
    cases cmd <;> simp [BeforeRelated,ReceiverBeforeFlight.party,ReceiverBeforeFlight.notices,ph,
      senderInput,fromR,fromS,toS,toR,state]
  | waiting offer =>
    rw [ph] at phase
    obtain ⟨state,ideal⟩ := phase
    cases offer with
    | none =>
      cases cmd <;> simp [BeforeRelated,ReceiverBeforeFlight.party,ReceiverBeforeFlight.notices,ph,
        senderInput,fromR,fromS,toS,toR,state,ideal,idealOffer,Ideal.inputStep,Ideal.initial,Ideal.select]
    | some offer =>
      cases cmd <;> simp [BeforeRelated,ReceiverBeforeFlight.party,ReceiverBeforeFlight.notices,ph,
        senderInput,fromR,fromS,toS,toR,state,ideal,idealOffer,Ideal.inputStep,Ideal.initial]

theorem before_route (H : ProofInterface.Tables K Q V) (s : ReceiverBeforeFlight.St P)
    (x : RoleState P) (cmd : SessionCommand P) (related : BeforeRelated P s x)
    (before : ReceiverBeforeFlight.cut s cmd = none) :
    (postRoute P tape zero S H x cmd).1 = (ReceiverBeforeFlight.route s cmd).1 ∧
      BeforeRelated P (ReceiverBeforeFlight.route s cmd).2 (postRoute P tape zero S H x cmd).2 := by
  cases cmd with
  | network q =>
    have step := network_before P S tape zero H s x q related before
    unfold postRoute ReceiverBeforeFlight.route
    simp only [Execution.route]
    generalize h : (ReceiverMachine.netStep P S tape zero x.1 q).run H x.2 = answer at step ⊢
    generalize h' : ReceiverBeforeFlight.wire s q = update at step ⊢
    obtain ⟨⟨r,x⟩,G,i⟩ := answer
    obtain ⟨r',s⟩ := update
    exact ⟨congrArg Execution.Reply.network step.1,step.2.2⟩
  | honestParty i cmd =>
    fin_cases i
    · have noReply : (ReceiverBeforeFlight.party 0 cmd s).1 = none := by
        cases cmd <;> cases h : s.phase with
        | closed => simp [ReceiverBeforeFlight.party,h]
        | waiting offer => cases offer <;> simp [ReceiverBeforeFlight.party,h]
      exact ⟨congrArg Execution.Reply.party noReply.symm,sender_before P s x cmd related⟩
    · exact ⟨rfl,related⟩
  | corruptParty i cmd =>
    fin_cases i
    · exact ⟨rfl,related⟩
    · cases cmd <;> exact ⟨rfl,related⟩

end Typed
end EchoOT.NativeImplementation.Receiver
