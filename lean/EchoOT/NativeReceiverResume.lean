module

public import EchoOT.NativeReceiverSegments
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverRoundResume
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeCutMap
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.Execution

/-! The real cursor after delivering an echo or submitting a late offer.
Resumption changes the mail and clock of the actor that emitted the command. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeCutMap ReceiverAfterChallenge
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Prim" => I.primitives i pub
local notation "Shadow" => Short I i pub
variable (G : O.Table i)
  (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))
local notation "Live" => OracleRoutines.bind (I.routines i pub) G
local instance : AddCommGroup (I.K i) := I.group i
local instance : DecidableEq (I.K i) := I.eqKey i
local instance : DecidableEq (Live).Challenge := I.eqChallenge i pub

def cursor (s : Snapshot Shadow) := HonestSimulation.cursorMap (native ρ σ) (s.restore G)

def actualNotice (s : Shadow) : Event (Prim).Challenge (Prim).Message → Notice (Prim).MessageCipher
  | .echo x m => afterEcho (P := Live) σ s.addresses x m
  | .late m => .send (Real.messageCiphertexts (Live) s.addresses σ m)

private theorem echo_step (s : Snapshot Shadow) (w : Word) (x : (Prim).Challenge)
    (m : Option (Real.Branches (Prim).Message))
    (decode : (I.realQuery i pub).decode w = some .deliverToSender)
    (phase : s.endpoint.phase = .echo m) (queued : s.endpoint.incoming[s.endpoint.nextSender]? = some (.inr x)) :
    sideStep (I.real i {1} pub G) (cursor I i pub G ρ σ s) (.schedule w) =
      cursor I i pub G ρ σ (applyNotice I i pub s (.side (.schedule w)) (afterEcho (P := Live) σ s.endpoint.addresses x m)) := by
  have delivered := ReceiverAfterChallenge.resume_echo (P := Live) ρ σ s.endpoint x m phase queued
  simp only [sideStep,Instance.real,decode,call,Execution.real,Execution.route,OracleRoutines.command,
    OracleRoutines.realQuery,cursor,Snapshot.restore,HonestSimulation.cursorMap]
  erw [delivered]
  rfl

private theorem offer_step (s : Snapshot Shadow) (w : Word) (a b : (Prim).Message)
    (decode : (I.partyInput i pub).decode w = some (.offer a b)) (phase : s.endpoint.phase = .late) :
    envStep (I.real i {1} pub G) (cursor I i pub G ρ σ s) (.party 0 w) =
      .resume (cursor I i pub G ρ σ (applyNotice I i pub s (.environment (.party 0 w))
        (.send (Real.messageCiphertexts (Live) s.endpoint.addresses σ (fun j => Ideal.select a b j))))) := by
  have offered := ReceiverAfterChallenge.resume_offer (P := Live) ρ σ s.endpoint a b phase
  simp only [envStep,Instance.real,routeWord,decode,call,Execution.real,Execution.route,OracleRoutines.command,
    cursor,Snapshot.restore,HonestSimulation.cursorMap]
  simp only [Finset.mem_singleton,Fin.zero_ne_one,↓reduceIte]
  erw [offered]
  rfl

theorem consume (s : Snapshot Shadow) (q : Request) (e : Event (Prim).Challenge (Prim).Message)
    (issued : event I i pub (.pending s q) = some e) :
    q.route (I.real i {1} pub G) (cursor I i pub G ρ σ s) =
      .resume (cursor I i pub G ρ σ (applyNotice I i pub s q (actualNotice I i pub G σ s.endpoint e))) := by
  cases q with
  | environment a =>
    cases a with
    | party j w =>
      cases h : (I.partyInput i pub).decode w with
      | none => simp [event,decoded,endpoint,h] at issued
      | some x =>
        fin_cases j <;> cases x <;> cases ph : s.endpoint.phase <;>
          simp [event,decoded,endpoint,h,cut,ph] at issued
        subst e
        exact offer_step I i pub G ρ σ s w _ _ h ph
    | _ => contradiction
  | side a =>
    cases a with
    | party j w => cases h : (I.partyInput i pub).decode w <;> simp [event,decoded,endpoint,h,cut] at issued
    | schedule w =>
      cases h : (I.realQuery i pub).decode w with
      | none => simp [event,decoded,endpoint,h] at issued
      | some x =>
        cases x with
        | deliverToSender =>
          cases ph : s.endpoint.phase <;> cases qd : s.endpoint.incoming[s.endpoint.nextSender]? with
          | none => simp [event,decoded,endpoint,h,cut,ph,qd] at issued
          | some x =>
            cases x <;> simp [event,decoded,endpoint,h,cut,ph,qd] at issued
            all_goals subst e
            all_goals exact congrArg Progress.resume (echo_step I i pub G ρ σ s w _ _ h ph qd)
        | _ => simp [event,decoded,endpoint,h,cut] at issued
    | _ => contradiction

end EchoOT.NativeReceiverSegments
