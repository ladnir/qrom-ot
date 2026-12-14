module

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# One-session ideal oblivious transfer

Each instance of the pinned UC machine represents one invocation. Party 0 is the
sender, party 1 is the receiver. Inputs can arrive in either order. The first
pair and the first choice bind. A statically corrupt sender may still abort
before release. The scheduler observes receiver activation and joint readiness;
it can delay release indefinitely. Only a receiver poll can consume the output.
The message type is a parameter (for equal-length strings use `BitVec ℓ`).
-/

public section

namespace EchoOT.Ideal

open Cslib Cslib.Crypto.Protocols.UC

inductive Input (M : Type) where
  | offer (left right : M)
  | choose (branch : Bool)
  | abort
  | poll

inductive Output (M : Type) where
  | received (message : M)
  | aborted
  deriving DecidableEq, Repr

inductive Schedule where
  | status
  | release
  deriving DecidableEq, Repr

/-- No input values or sender-only arrival event reach this port. -/
inductive Readiness where
  | waiting
  | receiverStarted
  | ready
  deriving DecidableEq, Repr

inductive Offer (M : Type) where
  | empty
  | pair (left right : M)
  | aborted

inductive Delivery where
  | pending
  | released
  | consumed

structure State (M : Type) where
  corruptSender : Bool
  offer : Offer M := .empty
  choice : Option Bool := none
  delivery : Delivery := .pending

@[expose] def initial (M : Type) (C : Finset (Fin 2)) : State M :=
  { corruptSender := decide ((0 : Fin 2) ∈ C) }

@[expose] def readiness {M : Type} (s : State M) : Readiness :=
  match s.choice, s.offer with
  | none, _ => .waiting
  | some _, .empty => .receiverStarted
  | some _, _ => .ready

@[expose] def select {M : Type} (left right : M) (b : Bool) : M :=
  if b then right else left

/-- Invalid role/command combinations, duplicates and premature polls leave
the state unchanged and return an empty reply. -/
@[expose] def inputStep {M : Type} (i : Fin 2) (x : Input M) (s : State M) :
    Option (Output M) × State M :=
  if i = 0 then
    match x, s.offer, s.delivery with
    | .offer l r, .empty, .pending => (none, { s with offer := .pair l r })
    | .abort, _, .pending =>
        (none, if s.corruptSender then { s with offer := .aborted } else s)
    | _, _, _ => (none, s)
  else
    match x, s.choice, s.delivery, s.offer with
    | .choose b, none, .pending, _ => (none, { s with choice := some b })
    | .poll, some b, .released, .pair l r =>
        (some (.received (select l r b)), { s with delivery := .consumed })
    | .poll, some _, .released, .aborted =>
        (some .aborted, { s with delivery := .consumed })
    | _, _, _, _ => (none, s)

@[expose] def scheduleStep {M : Type} (q : Schedule) (s : State M) : Readiness × State M :=
  let view := readiness s
  match q, view, s.delivery with
  | .release, .ready, .pending => (view, { s with delivery := .released })
  | _, _, _ => (view, s)

/-- A protocol may access the functionality's party ports through the pinned
library's static-corruption router. Only the backdoor controls delivery. -/
@[expose] def functionality (M : Type) :
    IdealFunctionality 2 (Input M) (Output M) Schedule Readiness where
  State := State M
  init _ C := pure (initial M C)
  onInput i x s := pure (inputStep i x s)
  onBackdoor q s := pure (scheduleStep q s)

theorem sender_no_output {M : Type} (x : Input M) (s : State M) :
    (inputStep 0 x s).1 = none := by
  cases s with | mk c o b d => cases x <;> cases o <;> cases d <;> rfl

theorem scheduler_reply {M : Type} (q : Schedule) (s : State M) :
    (scheduleStep q s).1 = readiness s := by
  unfold scheduleStep
  cases readiness s <;> cases q <;> cases s.delivery <;> rfl

/-- Arbitrary schedule commands leave the private inputs and their presence alone. -/
theorem schedule_preserves_inputs {M : Type} (q : Schedule) (s : State M) :
    (scheduleStep q s).2.offer = s.offer ∧ (scheduleStep q s).2.choice = s.choice := by
  unfold scheduleStep
  cases readiness s <;> cases q <;> cases s.delivery <;> exact ⟨rfl, rfl⟩

theorem input_order {M : Type} (C : Finset (Fin 2)) (l r : M) (b : Bool) :
    (inputStep 1 (.choose b) (inputStep 0 (.offer l r) (initial M C)).2).2 =
    (inputStep 0 (.offer l r) (inputStep 1 (.choose b) (initial M C)).2).2 := rfl

@[expose] def waitingForRelease {M : Type} (C : Finset (Fin 2)) (l r : M) (b : Bool) : State M :=
  (inputStep 1 (.choose b) (inputStep 0 (.offer l r) (initial M C)).2).2

theorem immutable_inputs {M : Type} (C : Finset (Fin 2)) (l r l' r' : M) (b b' : Bool) :
    let s := waitingForRelease C l r b
    inputStep 0 (.offer l' r') s = (none, s) ∧
      inputStep 1 (.choose b') s = (none, s) := ⟨rfl, rfl⟩

theorem receiver_poll_before_release {M : Type} (C : Finset (Fin 2)) (l r : M) (b : Bool) :
    let s := waitingForRelease C l r b
    inputStep 1 .poll s = (none, s) := rfl

theorem deliver_exactly_once {M : Type} (C : Finset (Fin 2)) (l r : M) (b : Bool) :
    let s := (scheduleStep .release (waitingForRelease C l r b)).2
    let delivered := inputStep 1 .poll s
    delivered.1 = some (.received (select l r b)) ∧
      inputStep 1 .poll delivered.2 = (none, delivered.2) := ⟨rfl, rfl⟩

theorem corrupt_sender_abort {M : Type} (l r : M) (b : Bool) :
    let s := (inputStep 0 .abort (waitingForRelease {0} l r b)).2
    (inputStep 1 .poll (scheduleStep .release s).2).1 = some .aborted := rfl

theorem honest_sender_cannot_abort {M : Type} (C : Finset (Fin 2)) (h : (0 : Fin 2) ∉ C)
    (l r : M) (b : Bool) :
    let s := waitingForRelease C l r b
    inputStep 0 .abort s = (none, s) := by
  simp [waitingForRelease, initial, inputStep, h]

/-- A complete honest schedule, from the actual functionality initializer to
the receiver output. The scheduler's two replies are publicly determined. -/
theorem initialized_delivery {M : Type} (κ : Nat) (C : Finset (Fin 2))
    (l r : M) (b : Bool) :
    (do
      let F := functionality M
      let s ← F.init κ C
      let (_, s) ← F.onInput 1 (.choose b) s
      let (before, s) ← F.onBackdoor .status s
      let (_, s) ← F.onInput 0 (.offer l r) s
      let (after, s) ← F.onBackdoor .release s
      let (out, _) ← F.onInput 1 .poll s
      pure (before, after, out)) =
    (pure (.receiverStarted, .ready, some (.received (select l r b))) :
      ProbComp (Readiness × Readiness × Option (Output M))) := rfl

/-- Initialization and each activation are deterministic and cost zero in the
library's oracle-call accounting. This is a separate metric from time. -/
theorem functionality_isBounded (M : Type) (κ : Nat) (C : Finset (Fin 2)) :
    ((functionality M).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  cases q <;> exact OracleComp.IsCostBounded.pure _ 0

end EchoOT.Ideal
