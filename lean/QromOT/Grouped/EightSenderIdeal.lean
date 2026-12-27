import QromOT.Grouped.EightSenderController

/-! # The sender simulator at the ideal OT and programmable oracle ports -/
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

variable {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value) (m : Local S)

theorem launch (b : IdealState S) (hp : m.phase = .start) :
    let t := m.t
    let v := publicAt (localTable sid g) t.K
    let msg := some (Message.keys t.k)
    Sim.Executes sid {0} (b,g) (tick true m)
      (msg,{m with phase := .checking,outbox := msg})
      (b,writeFirst sid g t.k t.z v) := by
  unfold tick
  rw [hp]
  refine (Sim.reads (publish_runs _ _)).bind ?_
  exact (Sim.program _).bind (Sim.done _)

variable (P : S.ReplyMsg)

theorem defer : Sim.Executes sid {0} ({},g) (handle m P) (none,m) ({},g) := by
  unfold handle
  exact Sim.ready.bind (Sim.done _)

def validate (T : S.Book) (t : Tape S) (P : S.ReplyMsg) :=
  verify (table T) S.decode t.r S.π t.k P

theorem validate_eq (T : S.Book) (t : Tape S) :
    validate T t P = if t.anchor ∈ accepted T t.k P t.K then
      some (selected (effective T t.k P t.K) t.anchor) else none := by
  exact verify_eq T t.k P t.K t.r t.anchor

variable (σ : Bits S.n)

theorem abort (h : validate (localTable sid g) m.t P = none) :
    Sim.Executes sid {0} ({choice := some σ},g) (handle m P)
      (none,{m with phase := .done}) ({choice := some σ,aborted := true},g) := by
  unfold handle
  refine Sim.ready.bind ?_
  refine (Sim.reads (check_runs _ _ _ _)).bind ?_
  unfold validate at h
  dsimp only
  rw [h]
  exact (Sim.release _).bind (Sim.done _)

theorem accept (x : Rows S.G) (h : validate (localTable sid g) m.t P = some x) :
    let δ := extract (effective (localTable sid g) m.t.k P m.t.K) m.t.anchor (enumeration S)
    let msg := some (Message.correction m.t.u)
    Sim.Executes sid {0} ({choice := some σ},g) (handle m P)
      (msg,{m with phase := .waiting x δ,outbox := msg}) ({choice := some σ},g) := by
  unfold handle
  refine Sim.ready.bind ?_
  refine (Sim.reads (check_runs _ _ _ _)).bind ?_
  unfold validate at h
  dsimp only
  rw [h]
  exact (Sim.reads (labels_runs _ _ _ _ _)).bind (Sim.done _)

theorem deliver (x : Rows S.G) (δ : Seed) (Y : Payload S.n)
    (hp : m.phase = .waiting x δ) (hi : m.inbox = some (.payload Y)) (start : Bool) :
    let M := unpad (localTable sid g) x δ m.t.u Y
    Sim.Executes sid {0} ({choice := some σ},g) (tick start m)
      (none,{m with phase := .done})
      ({pairs := some M,choice := some σ,delivered := true},g) := by
  unfold tick
  rw [hp,hi]
  refine (Sim.reads (offers_runs _ _ _ _ _)).bind ?_
  exact (Sim.send_result g _ σ).bind (Sim.done _)

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
