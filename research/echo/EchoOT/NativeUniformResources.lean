module

public import EchoOT.NativeReplayScheduler
public import EchoOT.NativeReference
public import EchoOT.NativeProofAdmission
public import EchoOT.NativeQuantumTape
public import EchoOT.SenderLWE
import all EchoOT.SenderLWE

/-! Resource bounds common to the actual native environment and adversary.
They depend on the two controllers, rather than on the setup, table, inputs,
or the dimension of any external reference. -/

public section

namespace EchoOT.NativeUniformResources

open LocalUC NativeReplayScheduler Turing.MultiTapeTM Cslib Cslib.Quantum

variable {O : Oracle}

structure PairBounds (Z A : Controller O) where
  cost : Budget
  environment : ∀ n w, let D := CircuitPort.Description Z.circuit n (Z.read n w)
    D.width + D.instructions.length ≤ cost.eval n
  adversary : ∀ n w, let D := CircuitPort.Description A.circuit n (A.read n w)
    D.width + D.instructions.length ≤ cost.eval n

theorem pairBounds (Z A : Controller O) : Nonempty (PairBounds Z A) := by
  obtain ⟨z,hz,zBound⟩ := Z.exists_step_bound
  obtain ⟨a,ha,aBound⟩ := A.exists_step_bound
  obtain ⟨scale,degree,bound⟩ := polynomiallyBounded_iff_le.mp (hz.add ha)
  exact ⟨⟨⟨scale,degree⟩,
    fun n w => (zBound n w).trans ((Nat.le_add_right ..).trans (bound n)),
    fun n w => (aBound n w).trans ((Nat.le_add_left ..).trans (bound n))⟩⟩

namespace PairBounds
variable {Z A : Controller O} (P : PairBounds Z A)

theorem widths (n : ℕ) : O.addressWidth n + O.answerWidth n ≤ P.cost.eval n := by
  let w := Z.read n []
  have h := (Z.circuit.wellFormed n w.length).query_le
  rw [Z.query_width, Z.answer_width] at h
  exact h.trans ((Nat.le_add_right ..).trans (P.environment n []))

theorem room (n : ℕ) : Room Z A n (P.cost.eval n) where
  zMemory := by
    let w := Z.read n []
    have fit := (Z.circuit.wellFormed n w.length).input_le
    rw [Z.input_width] at fit
    exact (Nat.le_add_left ..).trans (fit.trans ((Nat.le_add_right ..).trans (P.environment n [])))
  aMemory := by
    let w := A.read n []
    have fit := (A.circuit.wellFormed n w.length).input_le
    rw [A.input_width] at fit
    exact (Nat.le_add_left ..).trans (fit.trans ((Nat.le_add_right ..).trans (P.adversary n [])))
  zActivation w := (Nat.le_add_right ..).trans (P.environment n w)
  aActivation w := (Nat.le_add_right ..).trans (P.adversary n w)

theorem environment_steps (n : ℕ) (w : Word) :
    (CircuitPort.Description Z.circuit n (Z.read n w)).instructions.length ≤ P.cost.eval n :=
  (Nat.le_add_left ..).trans (P.environment n w)

theorem adversary_steps (n : ℕ) (w : Word) :
    (CircuitPort.Description A.circuit n (A.read n w)).instructions.length ≤ P.cost.eval n :=
  (Nat.le_add_left ..).trans (P.adversary n w)

/-- A fixed horizon covers all actual reachable read-only native schedules
with these two controller clocks. -/
@[expose] def horizon (n : ℕ) : ℕ :=
  (2 * Z.activations.eval n + A.activations.eval n + 2) * (P.cost.eval n + 4)

theorem horizon_polynomial : PolynomiallyBounded P.horizon :=
  (((PolynomiallyBounded.const 2).mul Z.activations.polynomiallyBounded).add
    A.activations.polynomiallyBounded |>.add (PolynomiallyBounded.const 2)).mul
    (P.cost.polynomiallyBounded.add (PolynomiallyBounded.const 4))

theorem cost_polytime : ComputableInPolyTime P.cost.eval encUnary encUnary := by
  unfold Budget.eval
  fun_prop

end PairBounds
/-- A single numeric polynomial bound for each native resource, fixed
across security parameters and independent of the private input state. -/
structure Profile where
  input : Budget
  qubits : Budget
  gates : Budget
  queries : Budget

abbrev Profile.at (P : Profile) (n : ℕ) : OracleCircuit.Resources :=
  ⟨P.qubits.eval n, P.gates.eval n, P.queries.eval n⟩

/-- Uniform description generation with arbitrary setup-independent quantum
advice of polynomial width. The circuit and profile are fixed once for the
whole parameter family. Changing advice cannot alter the circuit or budget. -/
structure DecisionFamily (O : Oracle) (P : Profile) where
  circuit : UniformOracleCircuitFamily
  adviceWidth : ℕ → ℕ
  advice : ∀ n, Qubits (adviceWidth n)
  normalized : ∀ n, ‖advice n‖ = 1
  initialWidth : ∀ n l, (circuit.description n l).quantumInputWidth = adviceWidth n
  queryWidth : ∀ n l, (circuit.description n l).queryWidth = O.addressWidth n
  answerWidth : ∀ n l, (circuit.description n l).responseWidth = O.answerWidth n
  within : ∀ n l, l ≤ P.input.eval n →
    let d := circuit.description n l
    d.instructions.Within d.width (P.at n)

namespace DecisionFamily
variable {P : Profile} (D : DecisionFamily O P)

abbrev test (n : ℕ) : SenderLWE.NativeTest O n where
  circuit := D.circuit
  adviceWidth := D.adviceWidth n
  advice := D.advice n
  normalized := D.normalized n
  inputWidth := D.initialWidth n
  queryWidth := D.queryWidth n
  responseWidth := D.answerWidth n

theorem advice_bound (n : ℕ) : D.adviceWidth n ≤ P.qubits.eval n := by
  have valid := (D.circuit.wellFormed n 0).input_le
  rw [D.initialWidth] at valid
  exact (Nat.le_add_left ..).trans (valid.trans (D.within n 0 (Nat.zero_le _)).1)

theorem nativeWithin (n : ℕ) {q r d : ℕ} (encode : SenderLWE.Challenge q r d ↪ Word)
    (length : ∀ c, (encode c).length ≤ P.input.eval n) :
    (D.test n).within encode (P.input.eval n) (P.at n) :=
  ⟨length, D.within n⟩

end DecisionFamily
end EchoOT.NativeUniformResources
