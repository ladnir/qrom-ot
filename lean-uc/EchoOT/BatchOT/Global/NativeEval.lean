import EchoOT.BatchOT.Global.NativeSequence
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.Programs

/-! # Closed-device execution of the sequential native hash calls -/

noncomputable section
namespace EchoOT.BatchOT.Global.NativeEval
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS NativeSequence
open Cslib.Crypto.Protocols.UC.Quantum.FreshPair Matrix
open scoped Kronecker

variable {P : Params} {W : Type}

/-- Native device operations in chronological order. -/
def gates (R : Routing P W) (st : FS.State P) : List HashPort → List (NativeSequence.Unitary W)
  | [] => [R.foreign]
  | h :: hs => R.enter h :: nativeOp R st h :: R.leave h :: gates R st hs

/-- Place one operation on the active register. -/
def placed [Wires W] (u : NativeSequence.Unitary W) : Gate (Wires.card W) :=
  place (u.wires.trans (Wires.equiv (W := W)).toEmbedding) u.gate

/-- The last unitary is the leftmost matrix factor. -/
def product [Wires W] : List (NativeSequence.Unitary W) → Gate (Wires.card W)
  | [] => 1
  | u :: us => product us * placed u

/-- The same operator on the joint basis with an arbitrary external reference. -/
def jointMatrix [Wires W] (Ref : Type) [DecidableEq Ref] (us : List (NativeSequence.Unitary W)) :
    Matrix (ClosedDev W Ref) (ClosedDev W Ref) ℂ :=
  (product us : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

@[simp] theorem jointMatrix_nil [Wires W] (Ref : Type) [DecidableEq Ref] :
    jointMatrix (W := W) Ref [] = 1 := by
  simp [jointMatrix, product]

theorem jointMatrix_cons [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (u : NativeSequence.Unitary W) (us : List (NativeSequence.Unitary W)) :
    jointMatrix Ref (u :: us) = jointMatrix Ref us * placedGate Ref u.wires u.gate := by
  rw [jointMatrix, product, UnitaryGroup.mul_val, jointMatrix, placedGate, ← mul_kronecker_mul,
    Matrix.one_mul, placed]

/-- Run a list of unitary device instructions and report a predetermined classical result. -/
def execute {α : Type} (result : α) : List (NativeSequence.Unitary W) →
    ProbOracleComp (Device W) α
  | [] => pure result
  | u :: us => device u >>= fun _ => execute result us

private theorem execute_bind_pure {α β : Type} (result : α) (f : α → β)
    (us : List (NativeSequence.Unitary W)) :
    (execute result us >>= fun a => pure (f a)) = execute (f result) us := by
  induction us with
  | nil => simp [execute]
  | cons u us ih => rw [execute, execute, bind_assoc]; exact bind_congr fun _ => ih

theorem resolved_eq_execute (R : Routing P W) (st : FS.State P) (hs : List HashPort) :
    resolved R st hs = execute (List.replicate hs.length none) (gates R st hs) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [resolved, ih]
    simp only [gates, execute, List.length_cons, List.replicate_succ]
    congr 1
    funext a
    congr 1
    funext b
    congr 1
    funext c
    exact execute_bind_pure _ (List.cons none) _

variable [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private theorem run_device (u : NativeSequence.Unitary W)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (device u) ρ =
      PMF.pure ((),ρ.evolve (placed u)) := by
  unfold device
  erw [ProbOracleComp.runWith_query]
  rfl

/-- For every joint density state, the closed device applies the product of placed gates.
The reference is included throughout the execution. -/
theorem run_execute {α : Type} (result : α) (us : List (NativeSequence.Unitary W))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (execute result us) ρ =
      PMF.pure (result,ρ.evolve (product us)) := by
  induction us generalizing ρ with
  | nil => simp [execute, product]
  | cons u us ih =>
    rw [execute, ProbOracleComp.runWith_bind, run_device, PMF.pure_bind, ih, product,
      DeviceState.evolve_mul]

/-- The actual state-threading FS network, with the device closed, executes deterministically
as the chronological product of its caller gates and the actual native XOR gates. -/
theorem run_protocol_closed (R : Routing P W) (C : Finset (Fin 2))
    (initial : ProbComp (FS.State P)) (st : FS.State P) (hs : List HashPort)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) ((realMachine C initial).runFrom (run R hs) st) ρ =
      PMF.pure ((List.replicate hs.length none,st), ρ.evolve (product (gates R st hs))) := by
  rw [run_protocol, resolved_eq_execute, execute_bind_pure, run_execute]

end EchoOT.BatchOT.Global.NativeEval
