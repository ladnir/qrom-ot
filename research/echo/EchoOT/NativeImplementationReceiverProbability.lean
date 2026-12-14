module

public import EchoOT.NativeVirtualCoupling
import all EchoOT.LocalUC

/-! A table-changing virtual side still spends one ordinary actor activation.
Its accepting mass is bounded by the incoming state norm. -/

public section
namespace EchoOT.NativeVirtualCoupling
open LocalUC HonestSimulation.Role
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T R : Type} [Fintype R]
  (Z A : Controller O) (M : Endpoint O n T) (stepper : VirtualStepper O n T) (pub : Word)

theorem virtualAccept_bounds (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    0 ≤ virtualAccept Z A M stepper pub s v ∧ virtualAccept Z A M stepper pub s v ≤ ‖v‖^2 := by
  match ph : s.next with
  | .environment =>
    rw [virtual_environment Z A M stepper pub s v ph]
    by_cases spent : s.envLeft = 0
    · simp [spent]
    · simp only [spent,↓reduceIte]
      let x := Z.read n (frame pub s.mail)
      let score (o : Z.Outcome n x) :=
        let ψ := envBranch Z A x s.table o v
        match envStep M s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖ψ‖^2 else 0
        | .resume t => virtualAccept Z A M stepper pub t ψ
      have valid (o : Z.Outcome n x) : 0 ≤ score o ∧ score o ≤ ‖envBranch Z A x s.table o v‖^2 := by
        cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
        | done b => cases b <;> simp [score,h]
        | resume t =>
          have small := envStep_rank M s _ ph spent h
          simpa only [score,h] using virtualAccept_bounds t (envBranch Z A x s.table o v)
      exact ⟨Finset.sum_nonneg (fun o _ => (valid o).1),
        (Finset.sum_le_sum fun o _ => (valid o).2).trans_eq (envBranch_total Z A x s.table v)⟩
  | .side =>
    rw [virtual_side Z A M stepper pub s v ph]
    by_cases spent : s.sideLeft = 0
    · simp only [spent,↓reduceIte]
      have small : (exitSide s).rank < s.rank := by simp [Cursor.rank,ph]
      exact virtualAccept_bounds (exitSide s) v
    · simp only [spent,↓reduceIte]
      let x := A.read n (frame pub s.mail)
      have valid (o : A.Outcome n x) := by
        let a := SideAction.decode (List.ofFn o)
        have small := stepper.rank s a ph spent
        exact virtualAccept_bounds (stepper.step s a) (sideBranch Z A x s.table o v)
      exact ⟨Finset.sum_nonneg (fun o _ => (valid o).1),
        (Finset.sum_le_sum fun o _ => (valid o).2).trans_eq (sideBranch_total Z A x s.table v)⟩
termination_by s.rank

end EchoOT.NativeVirtualCoupling
