module

public import QromOT.Grouped.IdealState

/-! # Split reply, late sender inputs and extraction at the ideal OT port -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Sim
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq Encoding

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid] (sid : Sid)
  (g : State Sid S.Value) (m : Memory S) (u : Correction P)

theorem receiver_defer :
    Executes sid {1} (({} : BatchState P),g) (receiverLast m u) (none,m) ({},g) := by
  unfold receiverLast
  exact ready.bind (done _)

theorem receiver_payload (M : P.Pairs) :
    let t := m.tape
    let v := select M (recover t.s u)
    let Y := Hidden.hiddenPayload (localTable sid g) t.s u t.pads v
    let msg := some (Message.payload Y)
    Executes sid {1} (({senderMsgs := some M} : BatchState P),g) (receiverLast m u)
      (msg,{m with stage := .done,fromSender := msg})
      ({senderMsgs := some M, receiverChoice := some (recover t.s u), delivered := true},g) := by
  unfold receiverLast
  refine ready.bind ?_
  refine (receive_result g M (recover m.tape.s u)).bind ?_
  exact (reads (Reads.selectedPayload_returns _ _ _ _ _)).bind (done _)

variable [LocalCodec S.codec]

/-- The simulator uses the input already present in its mailbox. The
digest changes under the wrapper's identity before the reply is returned. -/
theorem receiver_program (b : BatchState P) (k : S.First)
    (hs : m.stage = .start) (hk : m.fromReceiver = some (.keys k)) :
    let t := m.tape
    let R := splitResponse (localTable sid g) t.s k t.h t.tags
    let msg := some (Message.response R)
    Executes sid {1} (b,g) (receiver m)
      (msg,{m with stage := .check t.h,fromSender := msg})
      (b,writeDigest sid g R.1 t.h) := by
  unfold receiver
  rw [hs,hk]
  refine (reads (Reads.split_returns _ _ _ _ _)).bind ?_
  exact (program _).bind (done _)

theorem receiver_last (d : BitVec P.wb) (hs : m.stage = .check d)
    (hu : m.fromReceiver = some (.correction u)) :
    receiver m = receiverLast m u := by
  unfold receiver
  rw [hs,hu]

end QromOT.BatchOT.Grouped.Shape.Sim
