module

public import EchoOT.NativeReceiverTerminal
public import EchoOT.NativeSchedulerMemory
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeSchedulerInvariant
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeReplayTimeline
import all EchoOT.Execution

/-! Each continuation inherits its original key pair and smaller clocks. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline NativeCutMap ReceiverAfterChallenge
variable {K : Type} {P : Real.Primitives K}

private theorem party_addresses (j : Fin 2) (x : Ideal.Input P.Message) (s : St P) :
    (party j x s).2.addresses = s.addresses := by
  fin_cases j <;> cases x <;> cases ph : s.phase with
  | echo offer => cases offer <;> simp [party,ph]
  | late | closed => simp [party,ph]

private theorem wire_addresses (q : Network.Query P) (s : St P) :
    (wire s q).2.addresses = s.addresses := by
  cases q with
  | readSender | readReceiver | injectSender | injectReceiver => rfl
  | deliverToReceiver => by_cases r : s.nextReceiver < s.outgoing.size <;> simp [wire,r]
  | deliverToSender =>
    cases r : s.incoming[s.nextSender]? <;> cases ph : s.phase <;> simp [wire,r,ph,abort]

theorem route_addresses (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    (ReceiverAfterChallenge.route s q).2.addresses = s.addresses := by
  cases q with
  | network req => exact wire_addresses req s
  | honestParty j x | corruptParty j x =>
    by_cases c : j ∈ ({1} : Finset (Fin 2)) <;>
      simp [ReceiverAfterChallenge.route,Execution.route,c,party_addresses]

private theorem every_and {U V X B : Type} [Fintype U] [Fintype V] [Fintype X] {w : ℕ}
    (s : Script U V X w B) {a b : B → Prop} (ha : s.every a) (hb : s.every b) :
    s.every (fun x => a x ∧ b x) := by
  induction s with
  | terminal x => exact ⟨ha,hb⟩
  | localStep _ _ ih | oracle _ _ _ ih => exact ih ha hb
  | observe _ _ ih => exact fun x => ih x (ha x) (hb x)

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Shadow" => Short I i pub

def context (stage : Stage) (t : Real.Branches (I.K i)) (ec sc : ℕ) : Result Shadow → Prop
  | .pending s q => allowed stage s.endpoint.phase ∧
      ((decoded (endpoint I i pub) q).bind (cut s.endpoint)).isSome = true ∧
      s.endpoint.addresses = t ∧ s.envLeft ≤ ec ∧ s.sideLeft ≤ sc
  | _ => True

variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (fuel : ℕ)

theorem run_context (stage : Stage) (s : Snapshot Shadow) (prior : allowed stage s.endpoint.phase)
    (ec sc : ℕ) (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).every
      (context I i pub stage s.endpoint.addresses ec sc) := by
  let M := endpoint I i pub
  let stop := fun (t : Snapshot Shadow) q => ((decoded M q).bind (cut t.endpoint)).isSome
  have phase := run_phase (R := R) I i pub fits Z A room fuel stage s prior
  have clocks := run_valid (R := R) M fits Z A (I.publicWord i {1} pub) room rfl stop fuel s
  have keys := run_invariant (R := R) M (fun t : Shadow => t.addresses = s.endpoint.addresses) fits Z A
    (I.publicWord i {1} pub) room stop fuel s rfl (fun t _ ok _ cmd _ => (route_addresses t.endpoint cmd).trans ok)
  apply Script.every_mono _ (every_and _ phase (every_and _ clocks keys))
  intro b valid
  cases b with
  | output | exhausted => trivial
  | pending t q =>
    exact ⟨valid.1.1,valid.1.2,valid.2.2.1,valid.2.1.2.1.trans env,valid.2.1.2.2.trans side⟩

theorem updated_rank (s : Snapshot Shadow) (q : Request) (out : Notice (I.primitives i pub).MessageCipher)
    (ec sc : ℕ) (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc) :
    (applyNotice I i pub s q out).rank < 2*ec+sc+2 := by
  have arith (u v : ℕ) (next : Owner) (he : u ≤ ec) (hs : v ≤ sc) :
      2*u+v+(if next = .side then 1 else 0) < 2*ec+sc+2 := by split <;> omega
  cases q with
  | environment act =>
    cases act <;> apply arith <;> first | exact env | exact side | exact (Nat.sub_le _ _).trans env
  | side act =>
    cases act <;> apply arith <;> first | exact env | exact side | exact (Nat.sub_le _ _).trans side

end EchoOT.NativeReceiverSegments
