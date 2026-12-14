module

public import EchoOT.NativeReceiverFlight
public import EchoOT.ReceiverRoundResume
import all EchoOT.Network
import all EchoOT.Real
import all EchoOT.Execution
import all EchoOT.ReceiverCut
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.NativeReceiverFlight
import all EchoOT.NativeCutMap
import all EchoOT.ReceiverBeforeFlightNative
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverRoundResume
import all EchoOT.SenderBeforeChoice

/-! Moving the measured first-flight request to its live continuation. -/
public section
namespace EchoOT.NativeReceiverStart
open LocalUC NativeReplay NativeReplayScheduler NativeCutMap
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Prim" => I.primitives i pub
local notation "Before" => ReceiverBeforeFlight.Short I i pub
local notation "After" => ReceiverAfterChallenge.St (I.primitives i pub)

/-- The selector and its possible offer use only the retained public scheduling history
and the sender's previously received input. They read neither secret coins nor oracle. -/
def pendingOffer (s : Before) : Option (Real.Branches (Prim).Message) :=
  match s.phase with | .waiting m => m | .closed => none

def post (s : Snapshot Before) (t : Real.Branches (I.K i)) (ct : Real.Branches (Prim).ChallengeCipher)
    (π : (Prim).Proof) : Snapshot After where
  endpoint := {
    addresses := t
    phase := .echo (pendingOffer I i pub s.endpoint)
    incoming := s.endpoint.incoming
    outgoing := #[some (.inl (ct,π))]
    nextSender := s.endpoint.nextSender+1
    nextReceiver := s.endpoint.nextReceiver
    aborted := false}
  next := s.next
  envLeft := s.envLeft
  sideLeft := s.sideLeft-1
  mail := .reply (true :: (I.realReply i pub).encode .ok)

variable (H : O.Table i) (ρ : Real.ReceiverTape ((I.routines i pub).bind H))
  (σ : Real.SenderTape ((I.routines i pub).bind H))

def original (s : Snapshot Before) := HonestSimulation.cursorMap
  (ReceiverBeforeFlight.native ((I.routines i pub).bind H) ρ σ) (s.restore H)

theorem packet_data (s : Snapshot Before) (q : Request) (t : Real.Branches (I.K i))
    (h : NativeReceiverFlight.packet I i pub (.pending s q) = some t) :
    ∃ word, q = .side (.schedule word) ∧ (I.realQuery i pub).decode word = some .deliverToSender ∧
      s.endpoint.phase = .waiting (pendingOffer I i pub s.endpoint) ∧
      s.endpoint.incoming[s.endpoint.nextSender]? = some (.inl t) := by
  cases q with
  | environment act =>
    cases act with
    | party j w => cases eq : (I.partyInput i pub).decode w <;>
        simp [NativeReceiverFlight.packet,decoded,ReceiverBeforeFlight.endpoint,eq,ReceiverBeforeFlight.cut] at h
    | _ => contradiction
  | side act =>
    cases act with
    | party j w => cases eq : (I.partyInput i pub).decode w <;>
        simp [NativeReceiverFlight.packet,decoded,ReceiverBeforeFlight.endpoint,eq,ReceiverBeforeFlight.cut] at h
    | schedule w =>
      cases eq : (I.realQuery i pub).decode w with
      | none => simp [NativeReceiverFlight.packet,decoded,ReceiverBeforeFlight.endpoint,eq] at h
      | some req =>
        cases req with
        | deliverToSender =>
          cases ph : s.endpoint.phase <;> cases e : s.endpoint.incoming[s.endpoint.nextSender]? with
          | none => simp [NativeReceiverFlight.packet,decoded,ReceiverBeforeFlight.endpoint,eq,
                ReceiverBeforeFlight.cut,ReceiverBeforeFlight.issued,ph,e] at h
          | some x =>
            cases x <;> simp [NativeReceiverFlight.packet,decoded,ReceiverBeforeFlight.endpoint,eq,
              ReceiverBeforeFlight.cut,ReceiverBeforeFlight.issued,ph,e] at h
            all_goals subst t
            all_goals exact ⟨w,rfl,eq,by simp [pendingOffer,ph],rfl⟩
        | _ => simp [NativeReceiverFlight.packet,decoded,ReceiverBeforeFlight.endpoint,eq,ReceiverBeforeFlight.cut] at h
    | _ => contradiction

theorem post_eq (s : Snapshot Before) (t : Real.Branches (I.K i))
    (waiting : s.endpoint.phase = .waiting (pendingOffer I i pub s.endpoint))
    (distinct : t false ≠ t true) (ct : Real.Branches (Prim).ChallengeCipher) (π : (Prim).Proof) :
    HonestSimulation.cursorMap (ReceiverAfterChallenge.native ρ σ) ((post I i pub s t ct π).restore H) =
      ReceiverCut.finishCursor I i pub (original I i pub H ρ σ s)
        ⟨t,pendingOffer I i pub s.endpoint,distinct⟩ ct π := by
  have eq := ReceiverAfterChallenge.begin_eq ρ σ s.endpoint
    (⟨t,pendingOffer I i pub s.endpoint,distinct⟩ : ReceiverCut.Ready ((I.routines i pub).bind H))
    waiting ct π
  exact congrArg (fun net : Network.State ((I.routines i pub).bind H) =>
    (⟨net,H,s.next,.reply (true :: (I.realReply i pub).encode .ok),
      s.envLeft,s.sideLeft-1⟩ : Cursor O i _)) eq

local instance : AddCommGroup (I.K i) := I.group i

theorem consume (s : Snapshot Before) (q : Request) (t : Real.Branches (I.K i))
    (issued : NativeReceiverFlight.packet I i pub (.pending s q) = some t)
    (distinct : t false ≠ t true) :
    q.route (I.real i {1} pub H) (original I i pub H ρ σ s) =
      .resume (HonestSimulation.cursorMap (ReceiverAfterChallenge.native ρ σ)
        ((post I i pub s t (Real.challengeCiphertexts ((I.routines i pub).bind H) t σ)
          (Real.proofFor ((I.routines i pub).bind H) t σ)).restore H)) := by
  let := I.group i
  let := I.eqKey i
  obtain ⟨w,rfl,decode,waiting,queued⟩ := packet_data I i pub s q t issued
  let ready : ReceiverCut.Ready ((I.routines i pub).bind H) :=
    ⟨t,pendingOffer I i pub s.endpoint,distinct⟩
  have atCut : ReceiverCut.locate I i pub (original I i pub H ρ σ s) (.schedule w) = some ready := by
    simp [ReceiverCut.locate,decode,original,Snapshot.restore,HonestSimulation.cursorMap,ReceiverBeforeFlight.native,
      ReceiverCut.pending,waiting,ready]
    erw [queued]
    change (if h : t false = t true then none else some ⟨t,pendingOffer I i pub s.endpoint,h⟩) = some ready
    rw [dite_eq_right distinct]
  erw [post_eq I i pub H ρ σ s t waiting distinct]
  exact congrArg Progress.resume (ReceiverCut.sideStep_eq_finish I i pub _ _ ready atCut)

/-- A corrupt receiver can force this branch with probability one. The genuine
sender's abort stays readable in its log for the rest of the session. -/
def reject (s : Snapshot Before) : Snapshot Before :=
  {s with
    endpoint := {s.endpoint with phase := .closed, nextSender := s.endpoint.nextSender+1}
    sideLeft := s.sideLeft-1
    mail := .reply (true :: (I.realReply i pub).encode .ok)}

def aborted (s : Snapshot Before) (t : Real.Branches (I.K i)) : Snapshot After where
  endpoint := {
    addresses := t
    phase := .closed
    incoming := s.endpoint.incoming
    outgoing := #[none]
    nextSender := s.endpoint.nextSender+1
    nextReceiver := s.endpoint.nextReceiver
    aborted := true}
  next := s.next
  envLeft := s.envLeft
  sideLeft := s.sideLeft-1
  mail := .reply (true :: (I.realReply i pub).encode .ok)

theorem aborted_eq (s : Snapshot Before) (t : Real.Branches (I.K i)) :
    HonestSimulation.cursorMap (ReceiverAfterChallenge.native ρ σ) ((aborted I i pub s t).restore H) =
      original I i pub H ρ σ (reject I i pub s) := by
  simp [original,reject,aborted,Snapshot.restore,HonestSimulation.cursorMap,ReceiverAfterChallenge.native,
    ReceiverAfterChallenge.phase,ReceiverBeforeFlight.native,ReceiverBeforeFlight.notices]
  apply Array.toList_inj.mp
  erw [Array.toList_map]
  rfl

theorem consume_equal (s : Snapshot Before) (q : Request) (t : Real.Branches (I.K i))
    (issued : NativeReceiverFlight.packet I i pub (.pending s q) = some t)
    (equal : t false = t true) :
    q.route (I.real i {1} pub H) (original I i pub H ρ σ s) =
      .resume (original I i pub H ρ σ (reject I i pub s)) := by
  let := I.group i
  let := I.eqKey i
  let : DecidableEq ((I.routines i pub).bind H).Challenge := I.eqChallenge i pub
  obtain ⟨w,rfl,decode,waiting,queued⟩ := packet_data I i pub s q t issued
  simp only [Request.route,sideStep,Instance.real,decode,call,Execution.real,
    Execution.route,OracleRoutines.command,OracleRoutines.realQuery,Network.netStep,
    Network.deliverToSender,original,Snapshot.restore,HonestSimulation.cursorMap,
    ReceiverBeforeFlight.native,Array.getElem?_map]
  erw [queued]
  let P := (I.routines i pub).bind H
  have packet : Option.map (ReceiverBeforeFlight.unpack (P := P)) (some (.inl t)) = some (.addresses t) := rfl
  erw [packet]
  simp [Network.senderActivate,waiting,
    ReceiverBeforeFlight.notices,OracleRoutines.reply,OracleRoutines.realReply,acknowledge,encodeReply,reject]
  erw [Real.equal_addresses_rejected P σ t (pendingOffer I i pub s.endpoint) equal]

end EchoOT.NativeReceiverStart
