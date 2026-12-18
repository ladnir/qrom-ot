module

public import QromOT.Grouped.IdealState

/-! # Keys, checking, abort and extracted offers at the ideal OT port -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Sim
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq Encoding

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid] (sid : Sid)
  (g : State Sid S.Value) (m : Memory S) [LocalCodec S.codec]

theorem sender_program (b : BatchState P) (hs : m.stage = .start) :
    let t := m.tape
    let K : S.Keys := fun j => P.pubKey (localTable sid g ⟨.matrix,j.1⟩) (t.keys j.1 j.2)
    let g' := writeFirst sid g t.k t.z K
    let d := localTable sid g' ⟨.first,t.k⟩
    let msg := some (Message.keys t.k)
    Executes sid {0} (b,g) (sender true m)
      (msg,{m with stage := .check d,fromReceiver := msg}) (b,g') := by
  unfold sender
  rw [hs]
  refine (reads (Reads.publicKeys_returns _ _)).bind ?_
  refine (program _).bind ?_
  exact (reads (Reads.fetched _ .first _)).bind (done _)

variable (start : Bool) (d : BitVec P.wb) (R : S.Response)
  (hs : m.stage = .check d) (hr : m.fromSender = some (.response R)) (σ : P.Choice)

include hs hr in
theorem sender_defer :
    Executes sid {0} (({} : BatchState P),g) (sender start m) (none,m) ({},g) := by
  unfold sender
  rw [hs,hr]
  exact ready.bind (done _)

def validate (t : Tape S) (T : S.Table) (d : BitVec P.wb) (R : S.Response) :=
  verify T (branch t.keys t.r t.r.choice) d R

include hs hr in
theorem sender_abort (h : validate m.tape (localTable sid g) d R = none) :
    Executes sid {0} (({receiverChoice := some σ} : BatchState P),g)
      (sender start m) (none,{m with stage := .done})
      ({receiverChoice := some σ,aborted := true},g) := by
  unfold sender
  rw [hs,hr]
  refine ready.bind ?_
  refine (reads (Reads.inspect_returns _ _ _ _ _)).bind ?_
  unfold validate at h
  dsimp only
  rw [h]
  exact (release _).bind (done _)

include hs hr in
theorem sender_pass (x : P.Row → P.L) (h : validate m.tape (localTable sid g) d R = some x) :
    let t := m.tape
    let c := effective (localTable sid g) d R t.keys
    let msg := some (Message.correction t.u)
    Executes sid {0} (({receiverChoice := some σ} : BatchState P),g)
      (sender start m)
      (msg,{m with stage := .deliver (Grouped.selected c t.r.choice) (extract c t.r.choice S.cands),
                    fromReceiver := msg})
      ({receiverChoice := some σ},g) := by
  unfold sender
  rw [hs,hr]
  refine ready.bind ?_
  refine (reads (Reads.inspect_returns _ _ _ _ _)).bind ?_
  unfold validate at h
  dsimp only
  rw [h]
  exact done _

theorem sender_offer (Y : Payload P)
    (stage : let c := effective (localTable sid g) d R m.tape.keys
             m.stage = .deliver (Grouped.selected c m.tape.r.choice) (extract c m.tape.r.choice S.cands))
    (msg : m.fromSender = some (.payload Y)) :
    let t := m.tape
    let M := offer (localTable sid g) d R t.keys t.r.choice t.u Y
    Executes sid {0} (({receiverChoice := some σ} : BatchState P),g)
      (sender start m) (none,{m with stage := .done})
      ({senderMsgs := some M,receiverChoice := some σ,delivered := true},g) := by
  unfold sender
  rw [stage,msg]
  refine (reads (Reads.unmask_returns _ _ _ d R _ _)).bind ?_
  exact (send_result g _ σ).bind (done _)

end QromOT.BatchOT.Grouped.Shape.Sim
