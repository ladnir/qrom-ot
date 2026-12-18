import QromOT.Grouped.TranscriptReal

/-! # Triggering the receiver simulator and revealing just the selected messages -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
variable (T : S.Table) (t : Sim.Tape S)
  {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value)

def strategy := masked T t.s t.h t.tags t.pads
def visible := switch T (bound T t.s t.h)

def toIdeal (x : Log S) : Sim.Memory S :=
  {tape := t,fromReceiver := x.inbox,fromSender := outbox (strategy T t) x.stage
   stage := match x.stage with
     | .initial _ => .start
     | .replied .. => .check t.h
     | .finished .. => .done}

def toOT (x : Log S) : BatchState P :=
  match x.stage with
  | .initial p | .replied _ p => {senderMsgs := p}
  | .finished _ M u =>
    {senderMsgs := some M,receiverChoice := some (recover t.s u),delivered := true}

def Good (x : Log S) (code : Sim.Code S (Sim.Result S)) (y : Option S.Message × Log S) :=
  ∃ g', Sim.Executes sid {1} (toOT t x,g) code (y.1,toIdeal T t y.2) (toOT t y.2,g') ∧
    localTable sid g' = visible T t y.2 ∧ ForeignEq sid g' g

variable [LocalCodec S.codec]

theorem keys_ideal (p : Option P.Pairs) (k : S.First) (ht : localTable sid g = T) :
    let x : Log S := ⟨.initial p,some (.keys k)⟩
    Good T t sid g x (Sim.receiver (toIdeal T t x)) (tick (strategy T t) x) := by
  subst T
  let x : Log S := ⟨.initial p,some (.keys k)⟩
  refine ⟨_,Sim.receiver_program sid g (toIdeal (localTable sid g) t x) (toOT t x) k rfl rfl,
    local_write _ _ _ _,(ForeignEq.refl _ _).private_write _⟩

theorem payload_ideal (k : S.First) (M : P.Pairs) (u : Correction P)
    (ht : localTable sid g = bound T t.s t.h k) :
    let x : Log S := ⟨.replied k (some M),some (.correction u)⟩
    Good T t sid g x (Sim.receiver (toIdeal T t x)) (tick (strategy T t) x) := by
  let x : Log S := ⟨.replied k (some M),some (.correction u)⟩
  have a := Sim.receiver_payload sid g (toIdeal T t x) u M
  have e : Hidden.hiddenPayload (localTable sid g) t.s u t.pads (select M (recover t.s u)) =
      Hidden.hiddenPayload T t.s u t.pads (select M (recover t.s u)) := by
    rw [ht]
    simp only [Hidden.hiddenPayload,output,bound,install_other _ _ _ (d := .output) (by decide)]
  change Good _ _ _ _ x (Sim.receiver (toIdeal T t x)) _
  rw [Sim.receiver_last (toIdeal T t x) u t.h rfl rfl]
  dsimp only [toIdeal] at a
  rw [e] at a
  exact ⟨g,a,ht,ForeignEq.refl _ _⟩

theorem tick_ideal (x : Log S) (ht : localTable sid g = visible T t x) :
    Good T t sid g x (Sim.receiver (toIdeal T t x)) (tick (strategy T t) x) := by
  rcases x with ⟨a,v⟩
  cases a with
  | initial p =>
    cases v with
    | none => exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    | some v =>
      cases v with
      | keys k => exact keys_ideal T t sid g p k ht
      | _ => exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | replied k p =>
    cases v with
    | none => cases p <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    | some v =>
      cases v with
      | correction u =>
        cases p with
        | none =>
          let x : Log S := ⟨.replied k none,some (.correction u)⟩
          exact ⟨g,Sim.receiver_defer sid g (toIdeal T t x) u,ht,ForeignEq.refl _ _⟩
        | some M => exact payload_ideal T t sid g k M u ht
      | _ => cases p <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | finished => exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩

theorem net_ideal (x : Log S) (q : S.Schedule) (ht : localTable sid g = visible T t x) :
    Good T t sid g x (Sim.single {1} q (toIdeal T t x)) (network (strategy T t) q x) := by
  cases q with
  | read i => fin_cases i <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | deliver i =>
    fin_cases i
    · exact tick_ideal T t sid g x ht
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | inject i v =>
    fin_cases i
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    · exact tick_ideal T t sid g {x with inbox := some v} ht

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
