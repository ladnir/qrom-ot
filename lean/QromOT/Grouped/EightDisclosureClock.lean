import QromOT.Grouped.EightRunCheckIdeal
import QromOT.Grouped.EightUnseen

/-! # Coupling early and scheduled writes at first disclosure -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
open scoped Classical BigOperators

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (T U : S.Book) (k : S.KeysMsg) (f : Rule S)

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
    (∃ y, ∀ (k : S.KeysMsg) (f : Rule S), step k f i x = y) ∨
    ∀ (k : S.KeysMsg) (f : Rule S), live (step k f i x).2 := by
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

def beforeWrite (k : Pad → S.KeysMsg) (f : Pad → Rule S) (V : Pad → S.Book)
    (marks : Pad → Set S.Address) (disj : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n z, z ∉ marks n → V n z = T z) :
    Unseen (fun x : Trace S => live x = false)
      (fun n => step (k n) (f n)) (fun n _ => V n) (fun n => scene T (V n)) where
  back n i x hx := Bool.eq_false_iff.mpr fun e =>
    Bool.eq_false_iff.mp hx (remains (k n) (f n) i x e)
  late n x hx := by
    cases x with
    | inr => rfl
    | inl m => exact (ite_eq_left (Bool.eq_true_of_not_eq_false (show m.started ≠ false from hx))).symm
  fixed i x hx := by
    rcases fixed i x hx with ⟨y,hy⟩|h
    · exact Or.inl ⟨y,fun n => hy _ _⟩
    · exact Or.inr fun n u => Bool.eq_false_iff.mp u (h _ _)
  ref _ := T
  common x hx n := by
    cases x with
    | inr => cases hx
    | inl m => exact ite_eq_right (Bool.eq_false_iff.mp (show m.started = false from hx))
  marks _ := marks
  disj _ _ := disj
  off _ _ := off

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
