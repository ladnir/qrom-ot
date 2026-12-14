module

public import EchoOT.NativeStage
public import EchoOT.ReceiverAfterChallengeNative
public import EchoOT.ReceiverRoundResume
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeCutMap

/-! The public replay starts with a posted proof packet. Its next two
classical stopping points are a delivered echo and an offer, which may
already be waiting. After either abort or payload publication the original
environment and adversary continue, including any further oracle queries. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline
open ReceiverAfterChallenge NativeCutMap
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "P" => (I.primitives i pub)
local notation "Shadow" => Short I i pub

def event : Result Shadow → Option (Event (P).Challenge (P).Message)
  | .pending s q => (decoded (endpoint I i pub) q).bind (cut s.endpoint)
  | _ => none

def echo (x : Option (Result Shadow)) : Option (P).Challenge :=
  match x.bind (event I i pub) with
  | some (.echo c _) => some c
  | _ => none

def offer (x : Option (Result Shadow)) : Option (Real.Branches (P).Message) :=
  match x.bind (event I i pub) with
  | some (.echo _ m) => m
  | some (.late m) => some m
  | _ => none

/-- A pending command is already measured. Acknowledging it charges the
original actor once and returns the encoded reply to that same actor. -/
def applyNotice (s : Snapshot Shadow) (q : Request) (out : Notice (P).MessageCipher) : Snapshot Shadow :=
  match q with
  | .side (.schedule _) =>
    {s with
      endpoint := install {s.endpoint with nextSender := s.endpoint.nextSender+1} out
      sideLeft := s.sideLeft-1
      mail := .reply (true :: (I.realReply i pub).encode .ok)}
  | .environment (.party _ _) =>
    {s with endpoint := install s.endpoint out, envLeft := s.envLeft-1, mail := .reply []}
  | _ => s

variable {W : ℕ} (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) {R : Type} [Fintype R] (room : Room Z A i W) (fuel : ℕ)

noncomputable def runFrom (stopAtEvents : Bool) (s : Snapshot Shadow) : Flow (R := R) (T := Shadow) fits :=
  NativeReplayScheduler.run (endpoint I i pub) fits Z A (I.publicWord i {1} pub) room
    (fun s q => stopAtEvents && ((decoded (endpoint I i pub) q).bind (cut s.endpoint)).isSome) fuel s

/-- Successful echo when the offer is still absent enters the live scheduler.
An offer already recorded at delivery is available on the same measured branch. -/
noncomputable def untilOffer (e : Result Shadow) : Flow (R := R) (T := Shadow) fits :=
  match e with
  | .pending s q =>
    match event I i pub e with
    | some (.echo _ none) =>
      runFrom I i pub fits Z A room fuel true (applyNotice I i pub s q .wait)
    | _ => .terminal e
  | _ => .terminal e

noncomputable def finish (e : Result Shadow) (notice : Notice (P).MessageCipher) : Flow (R := R) (T := Shadow) fits :=
  match e with
  | .pending s q => runFrom I i pub fits Z A room fuel true (applyNotice I i pub s q notice)
  | _ => .terminal e

def decision : Option (Result Shadow) → Bool
  | some (.output b) => b
  | _ => false

variable (j : ℕ)
  (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)
include zc ac in
theorem runFrom_within (flag : Bool) (s : Snapshot Shadow) :
    (runFrom (R := R) I i pub fits Z A room fuel flag s).within (fuel*(j+4)) :=
  run_within _ _ _ _ _ _ _ fuel s j zc ac

include zc ac in
theorem untilOffer_within (e : Result Shadow) :
    (untilOffer (R := R) I i pub fits Z A room fuel e).within (fuel*(j+4)) := by
  cases e with
  | output | exhausted => trivial
  | pending s q =>
    simp only [untilOffer]
    split <;> first | exact runFrom_within I i pub fits Z A room fuel j zc ac _ _ | trivial

include zc ac in
theorem finish_within (e : Result Shadow) (out : Notice (P).MessageCipher) :
    (finish (R := R) I i pub fits Z A room fuel e out).within (fuel*(j+4)) := by
  cases e with
  | output | exhausted => trivial
  | pending s q => exact runFrom_within I i pub fits Z A room fuel j zc ac _ _

end EchoOT.NativeReceiverSegments
