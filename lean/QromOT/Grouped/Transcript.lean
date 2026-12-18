import QromOT.Grouped.SceneLaw
import QromOT.Grouped.IdealReceiver

/-! # Receiver-controlled transcripts

The sender's offer can precede or follow the first response. We retain
the correction that actually triggers delivery, independently of later
changes to the public mailbox.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript

inductive Stage (S : Shape P)
  | initial (pairs : Option P.Pairs)
  | replied (k : S.First) (pairs : Option P.Pairs)
  | finished (k : S.First) (M : P.Pairs) (u : Correction P)

structure Log (S : Shape P) where
  stage : Stage S := .initial none
  inbox : Option S.Message := none

abbrev Late (P : Params) := P.Pairs → Correction P → Payload P

structure Strategy (S : Shape P) where
  first : S.First → S.Response
  last : S.First → Late P

def accept (M : P.Pairs) : Stage S → Stage S
  | .initial none => .initial (some M)
  | .replied k none => .replied k (some M)
  | s => s

variable (f : Strategy S)

def outbox : Stage S → Option S.Message
  | .initial _ => none
  | .replied k _ => some (.response (f.first k))
  | .finished k M u => some (.payload (f.last k M u))

def tick (x : Log S) : Option S.Message × Log S :=
  match x.stage,x.inbox with
  | .initial p,some (.keys k) =>
    (some (.response (f.first k)),{x with stage := .replied k p})
  | .replied k (some M),some (.correction u) =>
    (some (.payload (f.last k M u)),{x with stage := .finished k M u})
  | _,_ => (none,x)

def network (q : S.Schedule) (x : Log S) : Option S.Message × Log S :=
  match q with
  | .read i => (if i = 0 then outbox f x.stage else x.inbox,x)
  | .inject i z => if i = 1 then tick f {x with inbox := some z} else (none,x)
  | .deliver i => if i = 0 then tick f x else (none,x)

def action : Action S (Log S)
  | .inl (j,u),x => (none,match j,u with
    | 0,.send M => {x with stage := accept M x.stage}
    | _,_ => x)
  | .inr (.inl _),x => (.inl none,x)
  | .inr (.inr q),x => let y := network f q x; (.inr y.1,y.2)

def view (T : S.Table) (active : S.First → S.Table)
    (done : S.First → P.Pairs → Correction P → S.Table) (x : Log S) :=
  match x.stage with
  | .initial _ => T
  | .replied k _ => active k
  | .finished k M u => done k M u

def switch (T : S.Table) (U : S.First → S.Table) := view T U (fun k _ _ => U k)

def actual (T : S.Table) (s : S.Sender) : Strategy S where
  first k := (respond T s k).1
  last k M := send T s M (respond T s k).2

def masked (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (noise : P.Check → ZMod 2) (pads : Fin P.n → P.M) : Strategy S where
  first k := splitResponse T s k h noise
  last _ M u := Hidden.hiddenPayload T s u pads (select M (recover s u))

def bound (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (k : S.First) :=
  install T (splitBody T s k h) h

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
