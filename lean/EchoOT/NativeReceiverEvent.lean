module

public import EchoOT.NativeReceiverHistory
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeReceiverHistory
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverRoundResume
import all EchoOT.NativeCutMap

/-! Classification of the measured command at a receiver replay boundary. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeCutMap ReceiverAfterChallenge
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Shadow" => Short I i pub

def EventStage {C M : Type} : Event C M → Stage
  | .echo _ _ => .echo
  | .late _ => .offer

def Receipt (q : Request) : Prop :=
  (∃ w, q = .side (.schedule w)) ∨ (∃ w, q = .environment (.party 0 w))

theorem event_stage (s : Snapshot Shadow) (q : Request) (e : Event (I.primitives i pub).Challenge (I.primitives i pub).Message)
    (stage : Stage) (stageOK : allowed stage s.endpoint.phase) (issued : event I i pub (.pending s q) = some e) :
    EventStage e = stage ∧ Receipt q := by
  cases q with
  | environment act =>
    cases act with
    | party j w =>
      cases eq : (I.partyInput i pub).decode w with
      | none => simp [event,decoded,endpoint,eq] at issued
      | some x =>
        fin_cases j <;> cases x <;> cases ph : s.endpoint.phase <;>
          simp [event,decoded,endpoint,eq,cut,ph] at issued
        subst e
        exact ⟨(by symm; simpa [ph,allowed,EventStage] using stageOK), .inr ⟨w,rfl⟩⟩
    | _ => contradiction
  | side act =>
    cases act with
    | party j w => cases eq : (I.partyInput i pub).decode w <;> simp [event,decoded,endpoint,eq,cut] at issued
    | schedule w =>
      cases eq : (I.realQuery i pub).decode w with
      | none => simp [event,decoded,endpoint,eq] at issued
      | some req =>
        cases req with
        | deliverToSender =>
          cases ph : s.endpoint.phase <;> cases entry : s.endpoint.incoming[s.endpoint.nextSender]? with
          | none => simp [event,decoded,endpoint,eq,cut,ph,entry] at issued
          | some x =>
            cases x <;> simp [event,decoded,endpoint,eq,cut,ph,entry] at issued
            all_goals subst e
            all_goals exact ⟨(by symm; simpa [ph,allowed,EventStage] using stageOK), .inl ⟨w,rfl⟩⟩
        | _ => simp [event,decoded,endpoint,eq,cut] at issued
    | _ => contradiction

theorem at_boundary (s : Snapshot Shadow) (q : Request) (stage : Stage) (t : Real.Branches (I.K i)) (ec sc : ℕ)
    (ok : context I i pub stage t ec sc (.pending s q)) :
    ∃ e, event I i pub (.pending s q) = some e ∧ EventStage e = stage ∧ Receipt q ∧
      s.endpoint.addresses = t ∧ s.envLeft ≤ ec ∧ s.sideLeft ≤ sc := by
  obtain ⟨phase,hit,addr,env,side⟩ := ok
  change (event I i pub (.pending s q)).isSome = true at hit
  obtain ⟨e,eq⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨st,receipt⟩ := event_stage I i pub s q e stage phase eq
  exact ⟨e,eq,st,receipt,addr,env,side⟩

theorem installed (s : Snapshot Shadow) (q : Request) (receipt : Receipt q) (out : Notice (I.primitives i pub).MessageCipher) :
    let next := applyNotice I i pub s q out
    next.endpoint.phase = (match out with | .wait => .late | _ => .closed) ∧
      next.endpoint.addresses = s.endpoint.addresses ∧
      next.envLeft ≤ s.envLeft ∧ next.sideLeft ≤ s.sideLeft := by
  rcases receipt with ⟨w,rfl⟩ | ⟨w,rfl⟩ <;> cases out <;>
    simp [applyNotice,install,abort]

end EchoOT.NativeReceiverSegments
