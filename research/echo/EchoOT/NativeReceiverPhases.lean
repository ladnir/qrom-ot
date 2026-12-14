module

public import EchoOT.NativeReceiverPostScore
public import EchoOT.NativeSchedulerInvariant
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReplayTimeline
import all EchoOT.NativeSchedulerInvariant
import all EchoOT.Execution

/-! The public stage at which each measured scheduler command can stop. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeCutMap ReceiverAfterChallenge
inductive Stage where | echo | offer | done

def allowed {M : Type} (stage : Stage) : Phase M → Prop
  | .echo _ => stage = .echo
  | .late => stage = .offer
  | .closed => True

variable {K : Type} {P : Real.Primitives K}
private theorem party_phase (stage : Stage) (i : Fin 2) (q : Ideal.Input P.Message) (s : St P)
    (h : allowed stage s.phase) : allowed stage (party i q s).2.phase := by
  fin_cases i <;> cases q <;> cases ph : s.phase with
  | echo offer => cases offer <;> simpa [party,ph,allowed] using h
  | late => simpa [party,ph,allowed] using h
  | closed => simp [party,ph,allowed]

private theorem wire_phase (stage : Stage) (q : Network.Query P) (s : St P)
    (h : allowed stage s.phase) : allowed stage (wire s q).2.phase := by
  cases q with
  | readSender | readReceiver | injectSender | injectReceiver => exact h
  | deliverToReceiver =>
    by_cases e : s.nextReceiver < s.outgoing.size <;> simpa [wire,e] using h
  | deliverToSender =>
    cases h' : s.incoming[s.nextSender]? with
    | none => simpa [wire,h'] using h
    | some x => cases ph : s.phase <;> simp [wire,h',ph,abort,allowed]

theorem route_phase (stage : Stage) (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P))
    (h : allowed stage s.phase) : allowed stage (ReceiverAfterChallenge.route s q).2.phase := by
  cases q with
  | network req => exact wire_phase stage req s h
  | honestParty i x =>
    by_cases corrupt : i ∈ ({1} : Finset (Fin 2)) <;>
      simp [ReceiverAfterChallenge.route,Execution.route,corrupt] <;>
      first | exact h | exact party_phase stage i x s h
  | corruptParty i x =>
    by_cases corrupt : i ∈ ({1} : Finset (Fin 2)) <;>
      simp [ReceiverAfterChallenge.route,Execution.route,corrupt] <;>
      first | exact h | exact party_phase stage i x s h

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Shadow" => Short I i pub
def valid (stage : Stage) : Result Shadow → Prop
  | .pending s q => allowed stage s.endpoint.phase ∧
      ((decoded (endpoint I i pub) q).bind (cut s.endpoint)).isSome = true
  | _ => True

variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (fuel : ℕ)

theorem run_phase (stage : Stage) (s : Snapshot Shadow) (prior : allowed stage s.endpoint.phase) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).every (valid I i pub stage) := by
  let M := endpoint I i pub
  let stop := fun (t : Snapshot Shadow) q => ((decoded M q).bind (cut t.endpoint)).isSome
  have inv := run_invariant (R := R) M (fun t : Shadow => allowed stage t.phase) fits Z A
    (I.publicWord i {1} pub) room stop fuel s prior (fun t _ ok _ cmd _ => route_phase stage t.endpoint cmd ok)
  apply NativeReplayTimeline.Script.every_mono _ inv
  intro b h
  cases b <;> exact h

theorem done_terminal (s : Result Shadow) (ok : valid I i pub .done s) :
    (match s with | .pending _ _ => False | _ => True) := by
  cases s with
  | output | exhausted => trivial
  | pending s q =>
    change False
    rcases ok with ⟨phase,hit⟩
    have isClosed : s.endpoint.phase = .closed := by
      change allowed Stage.done s.endpoint.phase at phase
      cases ph : s.endpoint.phase <;> simp_all [allowed]
    cases e : decoded (endpoint I i pub) q with
    | none => rw [e] at hit; contradiction
    | some x =>
      rw [e] at hit
      change (cut s.endpoint x).isSome = true at hit
      erw [closed_no_cut s.endpoint isClosed x] at hit
      contradiction

end EchoOT.NativeReceiverSegments
