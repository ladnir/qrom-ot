import EchoOT.BatchOT.Global.FourPortQuery

/-! # Public operator induced by the atomic four-port schedule -/

noncomputable section
namespace EchoOT.BatchOT.Global.FourPort
open Cslib.Quantum EchoOT.BatchOTq SessionRouting Matrix
open scoped Kronecker

variable {P : Params} {a b : ℕ} {Sid : Type} [DecidableEq Sid]

/-- The operator whose columns are the outputs of the four-port circuit on
the public computational basis, with its routing workspace restored. -/
def scheduledOperator (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) : Matrix (Word (a+b)) (Word (a+b)) ℂ :=
  fun i j => circuit L st s foreign (Ref := Unit)
    (fun v => if v.1 = j then 1 else 0) (i,())

theorem scheduledOperator_eq_xorGate (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) :
    scheduledOperator L st s foreign = (xorGate (direct L st s foreign) : Matrix _ _ ℂ) := by
  apply Matrix.ext
  intro i j
  rw [scheduledOperator, fourPorts_withReference, query_apply, xorGate_apply]
  have h : xorMap (direct L st s foreign) i = j ↔ i = xorMap (direct L st s foreign) j :=
    by
      constructor <;> intro e
      · rw [← e, xorMap_involutive (direct L st s foreign) i]
      · rw [e, xorMap_involutive (direct L st s foreign) j]
  simp only [h]
  rfl

/-- The scheduled operator as a native unitary gate. -/
def scheduledGate (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) : Gate (a+b) :=
  ⟨scheduledOperator L st s foreign, by
    rw [scheduledOperator_eq_xorGate]
    exact (xorGate (direct L st s foreign)).property⟩

theorem scheduledGate_eq_xorGate (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) :
    scheduledGate L st s foreign = xorGate (direct L st s foreign) :=
  Subtype.ext (scheduledOperator_eq_xorGate L st s foreign)

/-- The operator denotes the full schedule on arbitrary amplitudes, even with
the query entangled with a finite caller reference. -/
theorem scheduledOperator_withReference {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (L : Layout P Sid a b) (st : FS.State P) (s : Sid) (foreign : Word a → Word b)
    (ψ : Word (a+b) × Ref → ℂ) :
    ((scheduledOperator L st s foreign ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ ψ) =
      circuit L st s foreign ψ := by
  rw [scheduledOperator_eq_xorGate, fourPorts_withReference, query]

theorem scheduledGate_withReference {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (L : Layout P Sid a b) (st : FS.State P) (s : Sid) (foreign : Word a → Word b)
    (ψ : Word (a+b) × Ref → ℂ) :
    (((scheduledGate L st s foreign : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ ψ) =
      circuit L st s foreign ψ :=
  scheduledOperator_withReference L st s foreign ψ

end EchoOT.BatchOT.Global.FourPort
