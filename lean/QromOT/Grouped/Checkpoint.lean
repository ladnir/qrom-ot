import QromOT.Grouped.World
import QromOT.Grouped.LastMove

/-! # A single checkpoint in the corrupt sender's execution

Before the check, the public transcript only needs the first message.
After the check, the correction and the function on possible last
messages suffice. A packet delivered before the choice is buffered.
A later injection can replace it until the first actual check.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint

structure Before (S : Shape P) where
  started : Bool := false
  choice : Option P.Choice := none
  inbox : Option S.Message := none

abbrev Request (S : Shape P) := S.Response × P.Choice
abbrev Result (P : Params) := Option (Last P)
abbrev Rule (S : Shape P) := Request S → Result P

structure After (S : Shape P) where
  req : Request S
  inbox : Option S.Message
  payload : Option (Payload P) := none

def enter (a : Request S) : After S := {req := a, inbox := some (.response a.1)}

def answer (x : Result P) : Option S.Message := x.map fun y => .correction y.1

def decision (k : S.First) (x : Result P) : Option S.Message :=
  match x with
  | some y => some (.correction y.1)
  | none => some (.keys k)

def poll (x : Result P) (p : Option (Payload P)) : Option (OTOutput P.Output) :=
  match x with
  | none => some .aborted
  | some y => p.map fun z => .delivered (y.2 z)

def advance (m : After S) : After S :=
  match m.payload,m.inbox with
  | none, some (.payload y) => {m with payload := some y}
  | _,_ => m

def afterNet (k : S.First) (x : Result P) (q : S.Schedule) (m : After S) :
    Option S.Message × After S :=
  match q with
  | .deliver i => (none, if i = 1 then advance m else m)
  | .read i => (if i = 0 then m.inbox else decision k x,m)
  | .inject i msg => (none, if i = 0 then advance {m with inbox := some msg} else m)

def post (k : S.First) (x : Result P) (i : _) (m : After S) : CR S i × After S :=
  match i with
  | .inl (i,u) => (match i,u with | 1,.query => poll x m.payload | _,_ => none,m)
  | .inr (.inl _) => (.inl none,m)
  | .inr (.inr q) => let r := afterNet k x q m; (.inr r.1,r.2)

def push (k : S.First) (start : Bool) (m : Before S) :
    (Option S.Message × Before S) ⊕ Request S :=
  if m.started then
    match m.inbox,m.choice with
    | some (.response R),some σ => .inr (R,σ)
    | _,_ => .inl (none,m)
  else if start then .inl (some (.keys k),{m with started := true})
  else .inl (none,m)

def beforeNet (k : S.First) (q : S.Schedule) (m : Before S) :
    (Option S.Message × Before S) ⊕ Request S :=
  match q with
  | .deliver i => if i = 1 then push k true m else .inl (none,m)
  | .read i => .inl (if i = 0 then m.inbox else if m.started then some (.keys k) else none,m)
  | .inject i msg => if i = 0 then push k false {m with inbox := some msg} else .inl (none,m)

abbrev PreResult (S : Shape P) (i : _) :=
  (CR S i × Before S) ⊕ (Request S × (Result P → CR S i))

def pre (k : S.First) (i : _) (m : Before S) : PreResult S i :=
  match i with
  | .inl (j,u) => .inl (none,match j,u with
    | 1,.choose σ => {m with choice := m.choice.or (some σ)}
    | _,_ => m)
  | .inr (.inl _) => .inl (.inl none,m)
  | .inr (.inr q) =>
    match beforeNet k q m with
    | .inl y => .inl (.inr y.1,y.2)
    | .inr a => .inr (a,fun x => .inr (answer x))

abbrev Trace (S : Shape P) := Before S ⊕ After S

def step (k : S.First) (f : Rule S) (i : _) : Trace S → CR S i × Trace S
  | .inl m =>
    match pre k i m with
    | .inl y => (y.1,.inl y.2)
    | .inr (a,r) => (r (f a),.inr (enter a))
  | .inr m => let y := post k (f m.req) i m; (y.1,.inr y.2)

theorem stable (k : S.First) (x : Result P) (i : _) (m : After S) :
    (post k x i m).2.req = m.req := by
  rcases i with ⟨j,u⟩|⟨_,_⟩|q
  · rfl
  · rfl
  · have h (m : After S) : (advance m).req = m.req := by unfold advance; split <;> rfl
    cases q <;> simp only [post,afterNet] <;> split_ifs <;> first | rfl | exact h _

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
