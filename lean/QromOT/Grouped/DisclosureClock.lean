import QromOT.Grouped.RunCheckIdeal
import QromOT.Grouped.SceneLocal

/-! # Coupling early and scheduled writes at first disclosure -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open scoped Classical BigOperators

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (T U : S.Table) (k : S.First) (f : Rule S)

def live : Trace S → Bool
  | .inl m => m.started
  | .inr _ => true

theorem remains (i : _) (x : Trace S) (h : live x) :
    live (step k f i x).2 := by
  cases x with
  | inr => rfl
  | inl m =>
    rcases m with ⟨_|_,c,v⟩
    · cases h
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · fin_cases j <;> cases u <;> rfl
    · rfl
    · cases q with
      | read j => rfl
      | deliver j =>
        fin_cases j
        · rfl
        cases v with
        | none => cases c <;> rfl
        | some m => cases m <;> cases c <;> rfl
      | inject j msg => fin_cases j <;> cases msg <;> cases c <;> rfl

theorem fixed (i : _) (x : Trace S) (h : live x = false) :
    (∃ y, ∀ (k : S.First) (f : Rule S), step k f i x = y) ∨
    ∀ (k : S.First) (f : Rule S), live (step k f i x).2 := by
  cases x with
  | inr => cases h
  | inl x =>
    rcases x with ⟨_|_,c,v⟩
    · rcases i with ⟨j,u⟩|⟨j,u⟩|q
      · fin_cases j <;> cases u <;> exact Or.inl ⟨_,fun _ _ => rfl⟩
      · exact Or.inl ⟨_,fun _ _ => rfl⟩
      · cases q with
        | read j =>
          refine Or.inl ⟨(.inr (if j = 0 then v else none),.inl ⟨false,c,v⟩),?_⟩
          fin_cases j <;> intros <;> rfl
        | deliver j =>
          fin_cases j
          · exact Or.inl ⟨_,fun _ _ => rfl⟩
          · exact Or.inr fun _ _ => rfl
        | inject j msg => fin_cases j <;> exact Or.inl ⟨_,fun _ _ => rfl⟩
    · cases h

theorem late (Y : E.CallerProgram W Bool) (x : Trace S) (g : State Sid S.Value) (h : live x) :
    E.compile sid (fun _ => U) (step k f) Y x g =
    E.compile sid (scene T U) (step k f) Y x g := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      E.compileWith _ _ _ _ (.liftBind q next) _ _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg _ (funext fun a => ih a _ _ h)
    · exact congrArg _ (funext fun a => ih a _ _ h)
    · exact ih (step k f i x).1 _ _ (remains k f i x h)
    · have he : scene T U x = U := by
        cases x with
        | inr => rfl
        | inl m => exact ite_eq_left (show m.started = true from h)
      rw [he]
      exact congrArg _ (funext fun _ => ih () _ _ h)
    · exact ih _ _ _ h

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
