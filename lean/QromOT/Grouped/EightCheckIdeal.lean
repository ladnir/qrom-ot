import QromOT.Grouped.EightCheckReal

/-! # The checkpoint in the ideal controller's execution -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
variable (T : S.Book) (t : SenderGame.Tape S)

def idealRule : Rule S := fun a =>
  (SenderGame.validate T t a.1).map fun _ =>
    (t.u,fun Y j => SenderGame.offer T t.k a.1 t.K t.anchor t.u Y j (a.2 j))

def beforeIdeal (m : Before S) : SenderGame.Local S :=
  {t, inbox := m.inbox
   phase := if m.started then .checking else .start
   outbox := if m.started then some (.keys t.k) else none}

def beforeOT (m : Before S) : IdealState S := {choice := m.choice}

def afterIdeal (m : After S) : SenderGame.Local S :=
  let c := SenderGame.effective T t.k m.req.1 t.K
  let x := idealRule T t m.req
  {t,inbox := m.inbox,outbox := decision t.k x
   phase := match x,m.payload with
     | some _,none => .waiting (Grouped.selected c t.anchor) (extract c t.anchor (SenderGame.enumeration S))
     | _,_ => .done}

def afterOT (m : After S) : IdealState S :=
  let M := SenderGame.offer T t.k m.req.1 t.K t.anchor t.u
  match idealRule T t m.req,m.payload with
  | none,_ => {choice := some m.req.2,aborted := true}
  | some _,none => {choice := some m.req.2}
  | some _,some y => {choice := some m.req.2,pairs := some (M y),delivered := true}

def toIdeal : Trace S → SenderGame.Local S := Sum.elim (beforeIdeal t) (afterIdeal T t)
def toOT : Trace S → IdealState S := Sum.elim beforeOT (afterOT T t)

def resolveIdeal :
    ((Option S.Message × Before S) ⊕ Request S) → SenderGame.Result S × IdealState S
  | .inl (a,m) => ((a,beforeIdeal t m),beforeOT m)
  | .inr a => ((answer (idealRule T t a),afterIdeal T t (enter a)),afterOT T t (enter a))

variable {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value)


theorem inspect (R : S.ReplyMsg) (σ : (Bits S.n)) (start : Bool) (ht : localTable sid g = T) :
    let y := resolveIdeal T t (.inr (R,σ))
    Sim.Executes sid {0} (({choice := some σ} : IdealState S),g)
      (SenderGame.tick start (beforeIdeal t ⟨true,some σ,some (.response R)⟩)) y.1 (y.2,g) := by
  subst T
  let U := localTable sid g
  let m := beforeIdeal t ⟨true,some σ,some (.response R)⟩
  dsimp only [resolveIdeal,afterIdeal,enter,afterOT,idealRule]
  cases h : SenderGame.validate (localTable sid g) t R with
  | none => exact SenderGame.abort sid g m R σ h
  | some x =>
    have hs : x = selected (SenderGame.effective U t.k R t.K) t.anchor := by
      rw [SenderGame.validate_eq] at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction
    subst x
    exact SenderGame.accept sid g m R σ _ h

theorem advance_ideal (m : After S) (start : Bool) (ht : localTable sid g = T) :
    Sim.Executes sid {0} (afterOT T t m,g) (SenderGame.tick start (afterIdeal T t m))
      (none,afterIdeal T t (advance m)) (afterOT T t (advance m),g) := by
  subst T
  rcases m with ⟨⟨R,σ⟩,v,p⟩
  let U := localTable sid g
  let c := SenderGame.effective U t.k R t.K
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
          let m : SenderGame.Local S := {t,inbox := some (.payload Y), outbox := decision t.k (some y), phase := .waiting (Grouped.selected c t.anchor) (extract c t.anchor (SenderGame.enumeration S))}
          exact SenderGame.deliver sid g m σ _ _ Y rfl rfl start
        | _ => exact Sim.done _

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
