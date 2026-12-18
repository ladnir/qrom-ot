import QromOT.Grouped.World
import QromOT.Grouped.DelayedBank

/-! # Authentication survives absorption, even under full corruption -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held State controller_private)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb

variable {P : Params} {S : Shape P} {Sid AQ AR W α : Type} {LA : ℕ → AQ → Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

def allowed (Y : E.CallerProgram W α) :=
  ProbOracleComp.QueriesSatisfy (fun q => match q with
    | .inr ⟨.inr r,_⟩ => r.1 ∈ outside (held sid 2) Position.party C
    | _ => True) Y

theorem joint_allowed (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid C AQ AR LA)
    (k : ℕ) (z : List Bool) : E.allowed sid C (joint A C Z k z) :=
  by
    apply ProbOracleComp.QueriesSatisfy.mono (joint_scoped A C Z k z)
    rintro (op | ⟨i|r,e⟩) h <;> exact h

variable [DecidableEq Sid]

theorem preserved (g : State Sid S.Value) (c : GlobalPort.Caller (Position Sid 2))
    (hc : c ∈ outside (held sid 2) Position.party C) (w : Writes S.Value) :
    localTable sid (g.program c w).2 = localTable sid g := by
  rcases c with _|_|⟨t,_|i⟩
  · rfl
  · rfl
  · exact local_foreign sid g t (by rintro rfl; exact (controller_private sid C).2 hc) w
  · rfl

/-- Two global resources agree away from the reserved instance. -/
def ForeignEq (g g' : State Sid S.Value) :=
  ∀ t, t ≠ sid → localTable t g = localTable t g'

omit [DecidableEq Sid] in
theorem ForeignEq.refl (g : State Sid S.Value) : ForeignEq sid g g := fun _ _ => rfl

variable {sid} {g g' : State Sid S.Value}

theorem ForeignEq.write (h : ForeignEq sid g g') (c : GlobalPort.Caller (Position Sid 2))
    (w : Writes S.Value) :
    (g.program c w).1 = (g'.program c w).1 ∧
      ForeignEq sid (g.program c w).2 (g'.program c w).2 := by
  rcases c with _|_|⟨i,_|p⟩
  · exact ⟨rfl,h⟩
  · exact ⟨rfl,h⟩
  · refine ⟨rfl, fun t ht => funext fun x => ?_⟩
    have e := congrFun (h t ht) x
    unfold localTable at *
    rw [State.lookup_program,State.lookup_program,e]
  · exact ⟨rfl,h⟩

theorem ForeignEq.private_write (h : ForeignEq sid g g') (w : Writes S.Value) :
    ForeignEq sid (g.program (.component (⟨sid,none⟩ : Position Sid 2)) w).2 g' :=
  fun t ht => (local_foreign t g sid ht w).trans (h t ht)

theorem ForeignEq.response (h : ForeignEq sid g g') :
    E.answerAt sid (localTable sid g) (g'.answer E.answer E.address.dec) =
      g.answer E.answer E.address.dec := by
  funext u
  unfold answerAt
  cases hx : E.address.dec u with
  | none => simp [State.answer, CompressedOracle.typedTableAnswer, hx]
  | some a =>
    obtain ⟨t,x⟩ := a
    rw [State.answer_some _ _ hx,State.answer_some _ _ hx]
    dsimp only
    by_cases ht : t = sid
    · subst t; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right ht]
      exact congrArg _ (congrFun (h t ht).symm x)

end QromOT.BatchOT.Grouped.Shape.Encoding
