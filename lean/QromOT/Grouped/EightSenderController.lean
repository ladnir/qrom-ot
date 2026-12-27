import QromOT.Grouped.EightSenderReads
import QromOT.Grouped.BankWrite

/-! # Authenticated first-packet write and ideal sender controller -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Encoding
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {S : Suite}

section KeyWrite
variable {Sid : Type} [DecidableEq Sid]
  (sid : Sid) (st : State Sid S.Value) (k : S.KeysMsg) (z : S.Masks) (K : S.CellKeys)

def enumIndex (S : Suite) := Fintype.equivFin S.CellIndex


def writes : Writes S.Value :=
  (outerBank z).writes (enumIndex S) (prescribe k z K).2 ++
    (innerBank k).writes (enumIndex S) (prescribe k z K).1

theorem writes_length : (writes k z K).length = 2 * Fintype.card S.G * 8 := by
  simp only [writes,List.length_append,Slice.length,CellIndex,Fintype.card_prod,
    show Fintype.card Digit = 8 by decide,two_mul,add_mul]

def writeFirst : State Sid S.Value :=
  (st.program (.component (⟨sid,none⟩ : Position Sid 2)) (writes k z K)).2

theorem local_first :
    localTable sid (writeFirst sid st k z K) = program k z (localTable sid st) K := by
  funext x
  unfold program put
  rw [← Slice.lookup, ← Slice.lookup]
  unfold localTable writeFirst writes
  rw [State.lookup_program,ite_eq_left rfl,List.dlookup_append]
  cases ((outerBank z).writes (enumIndex S) (prescribe k z K).2).dlookup x <;> rfl

end KeyWrite

structure Tape (S : Suite) where
  keys : S.CellIndex → S.SK
  k : S.KeysMsg
  z : S.Masks
  anchor : Branches S
  u : Correction S.n

def Tape.K (t : Tape S) : Secrets S := fun i a => t.keys (i,a)
def Tape.r (t : Tape S) : S.TapeR :=
  ⟨fun i => t.K i (t.anchor i),t.anchor,0,0,t.u.1⟩

inductive Phase (S : Suite)
  | start
  | checking
  | waiting (x : Rows S.G) (δ : Seed)
  | done

structure Local (S : Suite) where
  t : Tape S
  phase : Phase S := .start
  inbox : Option S.Message := none
  outbox : Option S.Message := none

def init (key : ProbComp S.SK) : ProbComp (Local S) := do
  let keys ← QromOT.BatchOTq.samplePi (ι := S.CellIndex) key
  let k ← ProbComp.uniform S.KeysMsg
  let z ← ProbComp.uniform S.Masks
  let anchor ← ProbComp.uniform (Branches S)
  let u ← ProbComp.uniform (Correction S.n)
  return {t := ⟨keys,k,z,anchor,u⟩}

abbrev Result (S : Suite) := Option S.Message × Local S

def handle (m : Local S) (P : S.ReplyMsg) : Sim.Code S (Result S) := do
  if (← Sim.status).2 then
    let t := m.t
    match ← Sim.read (check t.r t.k P) with
    | none =>
      Sim.signal .abort
      return (none,{m with phase := .done})
    | some x =>
      let c ← Sim.read (allLabels t.k P t.K t.r)
      let δ := extract c t.anchor (enumeration S)
      let msg := some (Message.correction t.u)
      return (msg,{m with phase := .waiting x δ,outbox := msg})
  else return (none,m)

def tick (launch : Bool) (m : Local S) : Sim.Code S (Result S) := do
  match m.phase,m.inbox with
  | .start,_ =>
    if launch then
      let t := m.t
      let K ← Sim.read (publish t.K)
      Sim.submit (writes t.k t.z K)
      let msg := some (Message.keys t.k)
      return (msg,{m with phase := .checking,outbox := msg})
    else return (none,m)
  | .checking,some (.response P) => handle m P
  | .waiting x δ,some (.payload Y) =>
    let M ← Sim.read (readOffers x δ m.t.u Y)
    Sim.send M
    return (none,{m with phase := .done})
  | _,_ => return (none,m)

def step (q : S.Schedule) (m : Local S) : Sim.Code S (Result S) :=
  match q with
  | .read i => pure (if i = 0 then m.inbox else m.outbox,m)
  | .deliver i => if i = 1 then tick true m else pure (none,m)
  | .inject i msg => if i = 0 then tick false {m with inbox := some msg} else pure (none,m)

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
