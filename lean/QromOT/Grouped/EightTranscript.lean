import QromOT.Grouped.EightScene
import QromOT.Grouped.EightReceiverSimulator
/-! # Receiver-controlled transcripts

The sender's offer can precede or follow the first response. We retain
the correction that actually triggers delivery, independently of later
changes to the public mailbox.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {S : Suite}

namespace Transcript

inductive Stage (S : Suite)
  | initial (pairs : Option S.InputPairs)
  | replied (k : S.KeysMsg) (pairs : Option S.InputPairs)
  | finished (k : S.KeysMsg) (M : S.InputPairs) (u : Correction S.n)

structure Log (S : Suite) where
  stage : Stage S := .initial none
  inbox : Option S.Message := none

abbrev Late (S : Suite) := S.InputPairs → Correction S.n → Payload S.n

structure Strategy (S : Suite) where
  first : S.KeysMsg → S.ReplyMsg
  last : S.KeysMsg → Late S

def accept (M : S.InputPairs) : Stage S → Stage S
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

def view (T : S.Book) (active : S.KeysMsg → S.Book)
    (done : S.KeysMsg → S.InputPairs → Correction S.n → S.Book) (x : Log S) :=
  match x.stage with
  | .initial _ => T
  | .replied k _ => active k
  | .finished k M u => done k M u

def switch (T : S.Book) (U : S.KeysMsg → S.Book) := view T U (fun k _ _ => U k)


def actual (T : S.Book) (s : S.TapeS) : Strategy S where
  first k := (replyAt T s k).1
  last k M u := payloadAt T s (replyAt T s k).2 M u

variable (T : S.Book) (s : S.TapeS) (r : S.TapeR)

def pairs : Stage S → Option S.InputPairs
  | .initial p | .replied _ p => p
  | .finished _ M _ => some M

def toReal (x : Log S) : S.Memory :=
  {r,s,pairs := pairs x.stage,fromReceiver := x.inbox,fromSender := outbox (actual T s) x.stage
   sp := match x.stage with
     | .initial _ => .start
     | .replied k _ => .ready (replyAt T s k).2
     | .finished .. => .done}

theorem tick_real (x : Log S) :
    (senderStep (toReal T s r x)).step T =
      let y := tick (actual T s) x
      (y.1,toReal T s r y.2) := by
  rcases x with ⟨a,_|v⟩
  · cases a with
    | replied k p => cases p <;> rfl
    | _ => rfl
  · cases a with
    | initial p => cases v <;> rfl
    | replied k p => cases v <;> cases p <;> rfl
    | finished => cases v <;> rfl

theorem net_real (x : Log S) (q : S.Schedule) :
    (Suite.network {1} q (toReal T s r x)).step T =
      let y := network (actual T s) q x
      (y.1,toReal T s r y.2) := by
  cases q with
  | read i => fin_cases i <;> rfl
  | inject i v =>
    fin_cases i
    · rfl
    · exact tick_real T s r {x with inbox := some v}
  | deliver i =>
    fin_cases i
    · exact tick_real T s r x
    · rfl

variable {Sid W Ref : Type} [DecidableEq Sid] (sid : Sid)

theorem implements_real :
    Implements sid {1} (plainReal sid {1} S) (fun _ => T) (action (actual T s))
      (fun x m => m.1 = toReal T s r x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,g⟩ ⟨rfl,hg⟩
    refine ⟨(toReal T s r (action (actual T s) i x).2,g),?_,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · fin_cases j
      · cases u <;> try rfl
        rcases x with ⟨a,v⟩
        cases a with
        | initial p => cases p <;> rfl
        | replied k p => cases p <;> rfl
        | finished => rfl
      · rfl
    · rfl
    · dsimp only [plainReal,action]
      rw [hg,net_real]
  · rintro c w x ⟨m,g⟩ ⟨hm,hg⟩ hc
    exact ⟨⟨hm,(preserved sid g {1} c hc w).trans hg⟩,rfl⟩


end Transcript
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
