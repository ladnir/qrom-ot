import QromOT.Grouped.RunCheckReal
import QromOT.Grouped.IdealSender

/-! # The checkpoint in the ideal controller's execution -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
variable (T : S.Table) (t : Sim.Tape S)

def idealRule : Rule S := fun a =>
  (Sim.validate t T (T ⟨.first,t.k⟩) a.1).map fun _ =>
    lastIdeal T t.k a.1 t.keys a.2 t.r.choice t.u

def beforeIdeal (m : Before S) : Sim.Memory S :=
  {tape := t, fromSender := m.inbox
   stage := if m.started then .check (T ⟨.first,t.k⟩) else .start
   fromReceiver := if m.started then some (.keys t.k) else none}

def beforeOT (m : Before S) : BatchState P := {receiverChoice := m.choice}

def afterIdeal (m : After S) : Sim.Memory S :=
  let c := effective T (T ⟨.first,t.k⟩) m.req.1 t.keys
  let x := idealRule T t m.req
  {tape := t,fromSender := m.inbox,fromReceiver := decision t.k x
   stage := match x,m.payload with
     | some _,none => .deliver (Grouped.selected c t.r.choice) (extract c t.r.choice S.cands)
     | _,_ => .done}

def afterOT (m : After S) : BatchState P :=
  let M := offer T (T ⟨.first,t.k⟩) m.req.1 t.keys t.r.choice t.u
  match idealRule T t m.req,m.payload with
  | none,_ => {receiverChoice := some m.req.2,aborted := true}
  | some _,none => {receiverChoice := some m.req.2}
  | some _,some y => {receiverChoice := some m.req.2,senderMsgs := some (M y),delivered := true}

def toIdeal : Trace S → Sim.Memory S := Sum.elim (beforeIdeal T t) (afterIdeal T t)
def toOT : Trace S → BatchState P := Sum.elim beforeOT (afterOT T t)

def resolveIdeal :
    ((Option S.Message × Before S) ⊕ Request S) → Sim.Result S × BatchState P
  | .inl (a,m) => ((a,beforeIdeal T t m),beforeOT m)
  | .inr a => ((answer (idealRule T t a),afterIdeal T t (enter a)),afterOT T t (enter a))

variable {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value)
  [LocalCodec S.codec]

theorem inspect (R : S.Response) (σ : P.Choice) (start : Bool) (ht : localTable sid g = T) :
    let y := resolveIdeal T t (.inr (R,σ))
    Sim.Executes sid {0} (({receiverChoice := some σ} : BatchState P),g)
      (Sim.sender start (beforeIdeal T t ⟨true,some σ,some (.response R)⟩)) y.1 (y.2,g) := by
  subst T
  let U := localTable sid g
  let d := U ⟨.first,t.k⟩
  let m := beforeIdeal U t ⟨true,some σ,some (.response R)⟩
  dsimp only [resolveIdeal,afterIdeal,enter,afterOT,idealRule]
  cases h : Sim.validate t (localTable sid g) (localTable sid g ⟨.first,t.k⟩) R with
  | none => exact Sim.sender_abort sid g m start d R rfl rfl σ h
  | some x => exact Sim.sender_pass sid g m start d R rfl rfl σ x h

theorem advance_ideal (m : After S) (start : Bool) (ht : localTable sid g = T) :
    Sim.Executes sid {0} (afterOT T t m,g) (Sim.sender start (afterIdeal T t m))
      (none,afterIdeal T t (advance m)) (afterOT T t (advance m),g) := by
  subst T
  rcases m with ⟨⟨R,σ⟩,v,p⟩
  let U := localTable sid g
  let d := U ⟨.first,t.k⟩
  let c := effective U d R t.keys
  have ha : (advance (S := S) ⟨(R,σ),v,p⟩).req = (R,σ) := by
    unfold advance; split <;> rfl
  have hi : (advance (S := S) ⟨(R,σ),v,p⟩).inbox = v := by
    unfold advance; split <;> rfl
  dsimp only [afterIdeal,afterOT]
  rw [ha,hi]
  cases h : idealRule (localTable sid g) t (R,σ) with
  | none =>
    cases (advance (S := S) ⟨(R,σ),v,p⟩).payload <;> exact Sim.done (sid := sid) _
  | some y =>
    cases p with
    | some p => exact Sim.done _
    | none =>
      cases v with
      | none => exact Sim.done _
      | some v =>
        cases v with
        | payload Y =>
          let m : Sim.Memory S := {tape := t,fromSender := some (.payload Y), fromReceiver := decision t.k (some y), stage := .deliver (Grouped.selected c t.r.choice) (extract c t.r.choice S.cands)}
          exact Sim.sender_offer sid g m start d R σ Y rfl rfl
        | _ => exact Sim.done _

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
