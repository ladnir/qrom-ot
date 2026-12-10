module

public import EchoOT.NativeImplementationActivation
public import EchoOT.NativeImplementationFactor
import all EchoOT.NativeImplementationBatchState

/-!
# Exact routing on the live branch of the activation

The three classical routing pieces act as their selected ordinary gates
on the entire coherent one-hot eigenspace. The readout after routing is
therefore valid even when the wrapped memory is entangled.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Finset
open scoped BigOperators

private theorem circuit_eq_of_support {w : ℕ} (C D : Circuit w)
    (P : (Fin w → Bool) → Prop) (v : Qubits w)
    (matching : ∀ x, P x → C.eval (ket x) = D.eval (ket x))
    (supported : ∀ x, ¬ P x → v.ofLp x = 0) :
    C.eval v = D.eval v := by
  classical
  have expanded : v = ∑ x : Fin w → Bool, v.ofLp x • ket x := by
    ext x
    simp [ket_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [expanded]
  conv_rhs => rw [expanded]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases good : P x
  · rw [matching x good]
  · simp [supported x good]

private theorem classical_eval_support {w : ℕ} {gs : List GateCode}
    (P : (Fin w → Bool) → Prop) (wf : GateCode.IsClassical w gs) (v : Qubits w)
    (stays : ∀ x, P x → P (GateCode.classicalRun gs x))
    (supported : ∀ x, ¬ P x → v.ofLp x = 0) :
    ∀ x, ¬ P x → ((Circuit.ofCodes w gs).eval v).ofLp x = 0 := by
  classical
  intro x no
  have expanded : v = ∑ y : Fin w → Bool, v.ofLp y • ket y := by
    ext y
    simp [ket_apply, smul_eq_mul, mul_ite]
  rw [expanded]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases good : P y
  · have different : x ≠ GateCode.classicalRun gs y := fun eq => no (eq ▸ stays y good)
    simp [Circuit.eval_ofCodes_ket wf, ket_apply, different]
  · simp [supported y good]

@[expose] def ChosenFlags {O : Oracle} (A : Controller O) (cap : ℕ → ℕ) (n chosen : ℕ)
    {width : ℕ} (x : Fin width → Bool) : Prop :=
  ∀ i < candidateCount A n, readBit x (batchLayout A cap n i).selector = decide (i = chosen)

section Live
variable {O : Oracle} (A : Controller O) (cap : ℕ → ℕ)
  {n width chosen : ℕ}

theorem controllerTransfers_eval (port : MemoryPort)
    (hm : batchWidth A cap n + A.workspace n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n)
    (active : chosen < candidateCount A n) (v : Qubits width)
    (support : ∀ x, ¬ ChosenFlags A cap n chosen x → v.ofLp x = 0) :
    (Circuit.ofCodes width (controllerTransfers port A cap n (batchWidth A cap n))).eval v =
      (Circuit.ofCodes width (swapBlocks (memoryStart port A cap n chosen)
        (batchWidth A cap n) (A.workspace n))).eval v := by
  apply circuit_eq_of_support _ _ (ChosenFlags A cap n chosen) _ _ support
  intro x flags
  exact controllerTransfers_eval_ket port A cap n (batchWidth A cap n) width le_rfl hm
    bounded chosen active x flags

theorem controllerOutput_eval
    (hc : activationWidth A cap n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n)
    (active : chosen < candidateCount A n) (v : Qubits width)
    (support : ∀ x, ¬ ChosenFlags A cap n chosen x → v.ofLp x = 0) :
    (Circuit.ofCodes width (controllerOutput A cap n (activationCommand A cap n))).eval v =
      (Circuit.ofCodes width (copyCodes (batchLayout A cap n 0).offset (activationCommand A cap n)
        (A.circuit.description n chosen).outputWidth)).eval v := by
  apply circuit_eq_of_support _ _ (ChosenFlags A cap n chosen) _ _ support
  intro x flags
  have guard : batchWidth A cap n ≤ activationCommand A cap n := Nat.le_add_right ..
  have count := (A.circuit.wellFormed n chosen).output_le.trans (bounded chosen active)
  have sep : (batchLayout A cap n 0).offset + (A.circuit.description n chosen).outputWidth ≤
      activationCommand A cap n := by
    have bw := guard
    simp only [batchWidth, batchLayout, batchRegisters] at bw ⊢
    omega
  have outputFit : activationCommand A cap n + (A.circuit.description n chosen).outputWidth ≤ width :=
    (Nat.add_le_add_left count _).trans hc
  rw [Circuit.eval_ofCodes_ket (controllerOutput_classical A cap n _ _ guard hc bounded),
    Circuit.eval_ofCodes_ket (copyCodes_classical (Or.inl sep) (sep.trans
      ((Nat.le_add_right _ _).trans outputFit)) outputFit)]
  rw [controllerOutput_run A cap n _ _ guard hc bounded chosen active x flags]

theorem controllerOutput_preserves_flags
    (hc : activationWidth A cap n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n)
    (active : chosen < candidateCount A n) (v : Qubits width)
    (support : ∀ x, ¬ ChosenFlags A cap n chosen x → v.ofLp x = 0) :
    ∀ x, ¬ ChosenFlags A cap n chosen x →
      ((Circuit.ofCodes width (controllerOutput A cap n (activationCommand A cap n))).eval v).ofLp x = 0 := by
  have guard : batchWidth A cap n ≤ activationCommand A cap n := Nat.le_add_right ..
  have count := (A.circuit.wellFormed n chosen).output_le.trans (bounded chosen active)
  have sep : (batchLayout A cap n 0).offset + (A.circuit.description n chosen).outputWidth ≤
      activationCommand A cap n := by
    have bw := guard
    simp only [batchWidth, batchLayout, batchRegisters] at bw ⊢
    omega
  have outputFit : activationCommand A cap n + (A.circuit.description n chosen).outputWidth ≤ width :=
    (Nat.add_le_add_left count _).trans hc
  apply classical_eval_support _ (controllerOutput_classical A cap n _ _ guard hc bounded) v _ support
  intro x flags i hi
  rw [controllerOutput_run A cap n _ _ guard hc bounded chosen active x flags,
    copyCodes_run (Or.inl sep) outputFit]
  have before : (batchLayout A cap n i).selector < activationCommand A cap n := by
    have bw := guard
    simp only [batchWidth, batchLayout, batchRegisters] at bw ⊢
    omega
  rw [ite_eq_right (by omega), Bool.xor_false]
  exact flags i hi

/-- The padded native batch has chosen flags on its entire support. This
property permits the same routing after quantum states are superposed. -/
theorem batchSource_support
    (bounded : ∀ i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (active : chosen < candidateCount A n) (ψ : Qubits (A.circuit.description n chosen).width)
    (v : Qubits (batchWidth A cap n))
    (ready : v ∈ Retains (batchSourceBlock A cap n chosen bounded active) (BatchReady A cap n chosen) ψ) :
    ∀ x, ¬ ChosenFlags A cap n chosen x → v.ofLp x = 0 := by
  intro x wrong
  let E := batchSourceBlock A cap n chosen bounded active
  induction ready using Submodule.span_induction with
  | mem q h =>
    obtain ⟨u, hu, rfl⟩ := h
    rw [embedState_apply, ite_eq_right]
    intro agree
    apply wrong
    intro i hi
    have fit := (batchLayout_valid A cap n i hi (bounded i hi)).selector_lt
    let bit : Fin (batchWidth A cap n) := ⟨(batchLayout A cap n i).selector, fit⟩
    have unused (j : Fin (A.circuit.description n chosen).width) : E j ≠ bit := by
      intro eq
      have wire := congrArg Fin.val eq
      have jBound := j.isLt
      have capBound := bounded chosen active
      simp only [batchLayout, batchRegisters, E, batchSourceBlock, blockEmb_apply_val, bit] at wire
      omega
    have readU : readBit u (batchLayout A cap n i).selector = decide (i = chosen) := hu.2.2 i hi
    rw [readBit_of_lt _ fit, show x bit = u bit from agree bit unused]
    exact (readBit_of_lt u fit).symm.trans readU
  | zero => rfl
  | add p q _ _ hp hq => simp [hp, hq]
  | smul c v _ ih => simp [ih]

theorem ambient_batch_support
    (hw : 0 + batchWidth A cap n ≤ width)
    (bounded : ∀ i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (active : chosen < candidateCount A n) (ψ : Qubits (A.circuit.description n chosen).width)
    (v : Qubits (batchWidth A cap n))
    (ready : v ∈ Retains (batchSourceBlock A cap n chosen bounded active) (BatchReady A cap n chosen) ψ)
    (surround : Fin width → Bool) :
    ∀ x, ¬ ChosenFlags A cap n chosen x → (embedState (blockEmb 0 hw) surround v).ofLp x = 0 := by
  intro x wrong
  rw [embedState_apply]
  have zero : v.ofLp (x ∘ blockEmb 0 hw) = 0 := by
    apply batchSource_support A cap bounded active ψ v ready
    intro h
    apply wrong
    intro i hi
    have fit := (batchLayout_valid A cap n i hi (bounded i hi)).selector_lt
    have wide := fit.trans_le (by omega : batchWidth A cap n ≤ width)
    have noShift : blockEmb 0 hw ⟨(batchLayout A cap n i).selector,fit⟩ =
        ⟨(batchLayout A cap n i).selector,wide⟩ := Fin.ext (by simp [blockEmb_apply_val])
    have good := h i hi
    rwa [readBit_of_lt _ fit, Function.comp_apply, noShift, ← readBit_of_lt x wide] at good
  rw [zero, ite_self]

theorem activationProgram_eval_selected
    (hc : activationWidth A cap n ≤ width)
    (bounded : ∀ j i, i < candidateCount A j →
      (A.circuit.description j i).width + (A.circuit.description j i).instructions.length ≤ cap j)
    (active : chosen < candidateCount A n)
    (H : (Fin (batchRegisters A n).1 → Bool) → Fin (batchRegisters A n).2 → Bool)
    (u : Qubits width) (support : ∀ x, ¬ ChosenFlags A cap n chosen x → u.ofLp x = 0)
    (surround : Fin width → Bool) (hw : 0 + batchWidth A cap n ≤ width)
    (ψ : Qubits (A.circuit.description n chosen).width)
    (v : Qubits (batchWidth A cap n))
    (ready : v ∈ Retains (batchSourceBlock A cap n chosen (bounded n) active) (BatchReady A cap n chosen) ψ)
    (loaded : (Circuit.ofCodes width (swapBlocks (memoryStart .input A cap n chosen)
      (batchWidth A cap n) (A.workspace n))).eval u = embedState (blockEmb 0 hw) surround v) :
    let copied := Circuit.ofCodes width
      (copyCodes (batchLayout A cap n 0).offset (activationCommand A cap n)
        (A.circuit.description n chosen).outputWidth)
    let received := Circuit.ofCodes width (swapBlocks (memoryStart .retained A cap n chosen)
      (batchWidth A cap n) (A.workspace n))
    (OracleCircuit.toCircuit width H (activationProgram A cap n)).eval u =
      received.eval (copied.eval (embedState (blockEmb 0 hw) surround
        ((OracleCircuit.toCircuit (batchWidth A cap n) H (batchProgram A cap n)).eval v))) := by
  dsimp only
  have hm : batchWidth A cap n + A.workspace n ≤ width := (Nat.le_add_right ..).trans hc
  have capWidth i hi := (Nat.le_add_right _ _).trans (bounded n i hi)
  have wf := batchProgram_wellFormed A cap bounded n
  have arity : (batchRegisters A n).1 = O.addressWidth n := A.query_width n 0
  have answer : (batchRegisters A n).2 = O.answerWidth n := A.answer_width n 0
  rw [← arity, ← answer] at wf
  have batch := batchProgram_retains A cap n chosen (bounded n) active H ψ v ready
  have flags := ambient_batch_support A cap hw (bounded n) active _ _ batch surround
  have carry := controllerOutput_preserves_flags A cap hc capWidth active _ flags
  rw [activationProgram, OracleCircuit.toCircuit_append, Circuit.eval_append,
    OracleCircuit.toCircuit_append, Circuit.eval_append,
    OracleCircuit.toCircuit_append, Circuit.eval_append]
  simp only [classicalInstructions_semantics]
  rw [controllerTransfers_eval A cap .input hm capWidth active u support, loaded,
    (nativeProgram_extend (by omega : batchWidth A cap n ≤ width) H (batchProgram A cap n)
      wf surround v), controllerTransfers_eval A cap .retained hm capWidth active _ carry,
    controllerOutput_eval A cap hc capWidth active _ flags]

end Live

end EchoOT.NativeImplementation
