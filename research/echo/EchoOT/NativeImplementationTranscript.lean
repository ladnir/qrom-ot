module

public import EchoOT.NativeImplementationRole
import all EchoOT.LocalUC
import all EchoOT.CircuitPort

/-!
# Measured port branches of the native controller

The ordinary port decoder receives the native measured prefix. The retained
suffix carries the unnormalized amplitude from the compiled gate list on
each row of the untouched reference register.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators

theorem controller_branch_amplitude {O : Oracle} (S : Controller O)
    (n : ℕ) (word : Word) (H : O.Table n) {R : Type} [Fintype R]
    (o : S.Outcome n word) (v : EuclideanSpace ℂ (R × S.Memory n))
    (r : R) (mem : S.Memory n) :
    let ψ : Qubits (S.circuit.description n word.length).quantumInputWidth :=
      ClassicalPort.residual r (Controller.inputOrder S n word R v)
    let label := (splitEquiv (CircuitPort.replyWires S.circuit n word)).symm
      (o, mem ∘ Controller.suffixWires S n word)
    (S.branch n word H o v).ofLp (r,mem) =
      (S.circuit.run n word (S.table n word H) ψ).ofLp label := by
  rfl

section Compiled
variable {O : Oracle} {A : Controller O} {cap : ℕ → ℕ}
  {prep post : WordRoutine} {P : prep.Block} {Q : post.Block}
  (L : SimulatorLayout A cap prep post P Q)
  (capTime : ComputableInPolyTime cap encUnary encUnary)
  (bounded : ∀ n i, i < candidateCount A n →
    (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
  (receive ticks : Budget)

theorem SimulatorLayout.branch_amplitude
    (n : ℕ) (word : Word) (H : O.Table n) {R : Type} [Fintype R]
    (o : (L.controller capTime bounded receive ticks).Outcome n word)
    (v : EuclideanSpace ℂ (R × Bits (L.workspace n))) (r : R) (memory : Bits (L.workspace n)) :
    let C := L.controller capTime bounded receive ticks
    let s : OracleInputSize := ⟨n,word.length⟩
    let H' := C.table n word H
    let ψ : Qubits (L.workspace n) := ClassicalPort.residual r (Controller.inputOrder C n word R v)
    let label := (splitEquiv (CircuitPort.replyWires C.circuit n word)).symm
      (o, memory ∘ Controller.suffixWires C n word)
    let result := (Circuit.ofCodes (L.width s) (L.finish s)).eval
      ((OracleCircuit.toCircuit (L.width s) H' (activationProgram A cap n)).eval
        ((OracleCircuit.toCircuit (L.width s) H' (L.portRead s)).eval
          ((Circuit.ofCodes (L.width s) (L.coinCodes s ++ L.prepare s)).eval
            (L.preparationFamily.initialState n word ψ))))
    (C.branch n word H o v).ofLp (r,memory) = result.ofLp label := by
  dsimp only
  rw [controller_branch_amplitude, L.controller_run]

/-- A measured prefix is routed through the existing side port, including
the command decoder, scheduler endpoints and clock. -/
def SimulatorLayout.next {T : Type} {n : ℕ} (M : Endpoint O n T) (pub : Word) (s : Cursor O n T)
    (o : (L.controller capTime bounded receive ticks).Outcome n
      ((L.controller capTime bounded receive ticks).read n (LocalUC.frame pub s.mail))) : Cursor O n T :=
  sideStep M s (SideAction.decode (List.ofFn o))

theorem SimulatorLayout.accept_readout {T R : Type} [Fintype R] {n : ℕ} (Z : Controller O)
    (M : Endpoint O n T) (pub : Word) (s : Cursor O n T)
    (v : EuclideanSpace ℂ (Joint Z (L.controller capTime bounded receive ticks) n R))
    (active : s.next = .side) (running : s.sideLeft ≠ 0) :
    let S := L.controller capTime bounded receive ticks
    let x := S.read n (LocalUC.frame pub s.mail)
    accept Z S M pub s v = ∑ o : S.Outcome n x,
      accept Z S M pub (L.next capTime bounded receive ticks M pub s o) (sideBranch Z S x s.table o v) := by
  dsimp only
  rw [accept_side _ _ _ _ _ _ active, ite_eq_right running]
  rfl

theorem SimulatorLayout.next_private {T : Type} {n : ℕ} (M : Endpoint O n T)
    (pub : Word) (s : Cursor O n T)
    (o : (L.controller capTime bounded receive ticks).Outcome n
      ((L.controller capTime bounded receive ticks).read n (LocalUC.frame pub s.mail)))
    (opaqueOutput : ∃ w, List.ofFn o = false :: true :: w) :
    L.next capTime bounded receive ticks M pub s o =
      {s with sideLeft := s.sideLeft - 1, mail := .reply []} := by
  obtain ⟨w,eq⟩ := opaqueOutput
  unfold SimulatorLayout.next
  rw [eq, sideStep_private]

end Compiled
end EchoOT.NativeImplementation
