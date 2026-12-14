module

public import EchoOT.NativeImplementationReceiverSchedule
import all EchoOT.LocalUC
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverRoundResume
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReplayScheduler

/-!
# Resume the measured split-replay boundaries

A delivered echo charges the side activation that already measured it.
A late offer charges the existing environment activation. Both lift to
related cursors with the same mail, oracle table, and clocks.
-/

public section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine ReceiverAfterChallenge NativeReplay NativeReplayScheduler HonestSimulation

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Base" => I.primitives i pub
local instance : AddCommGroup (I.K i) := I.group i
local instance : DecidableEq (I.K i) := I.eqKey i
local instance : DecidableEq (Base).Challenge := I.eqChallenge i pub

variable {QA V SC : Type} [DecidableEq QA]
  (S : ProofInterface.Scheme QA V (ProofInterface.Statement (I.primitives i pub))
    (ProofInterface.Witness (I.primitives i pub)) (I.primitives i pub).Proof
    (I.primitives i pub).ProofCoins SC)
  (ρ : ReceiverMachine.Tape (I.primitives i pub) SC) (z : (I.primitives i pub).Message)
  (G : ProofInterface.Tables (I.K i) QA V)
  (keys : Real.Branches (I.K i))

local notation "M" => endpoint I i pub
local notation "N" => withRoute M (postRoute Base ρ z S G)
local notation "E" => withRoute M (eagerRoleRoute I i pub S ρ z G)
local notation "Both" => Coupled Base keys
local notation "toShadow" => (Coupled.shadow Base (keys := keys))
local notation "toRole" => (Coupled.role Base (keys := keys))
local notation "snapshot" => (fun (s : Cursor O i Both) => Snapshot.capture (cursorMap toShadow s))

include S ρ z G

theorem echo_cursor (s : Cursor O i Both) (word : Word) (echo : (Base).Challenge)
    (offer : Option (Real.Branches (Base).Message))
    (decode : (I.realQuery i pub).decode word = some .deliverToSender)
    (phase : (toShadow s.endpoint).phase = .echo offer)
    (queued : (toShadow s.endpoint).incoming[(toShadow s.endpoint).nextSender]? = some (.inr echo)) :
    ∃ t : Cursor O i Both,
      cursorMap toShadow t = (NativeReceiverSegments.applyNotice I i pub (snapshot s)
        (.side (.schedule word)) (splitNotice Base ρ z keys echo offer)).restore s.table ∧
      cursorMap toRole t = sideStep N (cursorMap toRole s) (.schedule word) := by
  have installed := echo_install Base ρ z S G keys (toShadow s.endpoint) (toRole s.endpoint)
    offer echo phase queued s.endpoint.2
  generalize hResult : (ReceiverMachine.netStep Base S ρ z (toRole s.endpoint).1
    .deliverToSender).run G (toRole s.endpoint).2 = output at installed
  obtain ⟨⟨reply,role⟩,fresh,ideal⟩ := output
  obtain ⟨rfl,sameTable,related⟩ := installed
  subst fresh
  let next := NativeReceiverSegments.applyNotice I i pub (snapshot s) (.side (.schedule word))
    (splitNotice Base ρ z keys echo offer)
  let t : Cursor O i Both :=
    ⟨⟨(next.endpoint,(role,ideal)),related⟩,s.table,next.next,next.mail,next.envLeft,next.sideLeft⟩
  refine ⟨t,rfl,?_⟩
  have ack : postRoute Base ρ z S G (toRole s.endpoint) (.network .deliverToSender) =
      (.network .ok,(role,ideal)) := by simp [postRoute,hResult]
  have decoded : (M).networkQuery.decode word = some .deliverToSender := decode
  simp only [sideStep,withRoute,decoded,call,acknowledge,encodeReply,cursorMap]
  erw [ack]
  rfl

/-- The eager projection consumes the measured offer once. Its role state
is the normalization of the deferred release and poll endpoint. -/
theorem late_cursor (s : Cursor O i Both) (word : Word) (l r : (Base).Message)
    (decode : (I.partyInput i pub).decode word = some (.offer l r))
    (phase : (toShadow s.endpoint).phase = .late) :
    ∃ (b : Bool) (t : Cursor O i (ClosedCoupled Base keys)),
      (toRole s.endpoint).1.phase = .pending keys b ∧
      cursorMap (fun x : ClosedCoupled Base keys => toShadow x.1) t =
        (NativeReceiverSegments.applyNotice I i pub (snapshot s) (.environment (.party 0 word))
          (.send (splitCipher Base ρ z keys b (fun j => Ideal.select l r j)))).restore s.table ∧
      envStep E (cursorMap toRole s) (.party 0 word) =
        .resume (cursorMap (fun x : ClosedCoupled Base keys => toRole x.1) t) := by
  let offer := fun j => Ideal.select l r j
  obtain ⟨b,pending,_,related⟩ := late_install Base ρ z G keys (toShadow s.endpoint)
    (toRole s.endpoint) offer phase s.endpoint.2
  change Related Base keys _ (normalize Base ρ z (senderInput Base (toRole s.endpoint) (.offer l r))) at related
  let next := NativeReceiverSegments.applyNotice I i pub (snapshot s) (.environment (.party 0 word))
    (.send (splitCipher Base ρ z keys b offer))
  let x := normalize Base ρ z (senderInput Base (toRole s.endpoint) (.offer l r))
  let t : Cursor O i (ClosedCoupled Base keys) :=
    ⟨⟨⟨(next.endpoint,x),related⟩,rfl⟩,s.table,next.next,next.mail,next.envLeft,next.sideLeft⟩
  refine ⟨b,t,pending,rfl,?_⟩
  have decoded : (M).partyInput.decode word = some (.offer l r) := decode
  simp only [envStep,withRoute,routeWord,decoded,call,eagerRoleRoute,postRoute,Prod.map_apply,
    eq_self,ite_true,id_eq,acknowledge,encodeReply]
  rfl

end EchoOT.NativeImplementation.Receiver
