module

public import EchoOT.NativeImplementationProgram
import all EchoOT.NativeImplementationDispatch

/-!
# Disabled native program candidates

A disabled candidate changes only its disposable Hadamard wires. This is an
operator equality on the complete subspace with the required classical bits.
The physical oracle remains the same at every query.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum

@[expose] def ProgramLayout.Idle {width : ℕ} (L : ProgramLayout) (x : Fin width → Bool) : Prop :=
  readBit x L.selector = false ∧ readBit x L.scratch = false ∧
    ∀ j < L.address, readBit x j = false

@[expose] def ProgramLayout.IdleState {width : ℕ} (L : ProgramLayout) (ψ : Qubits width) : Prop :=
  ∀ x, ¬ L.Idle x → ψ.ofLp x = 0

@[expose] def idleBlock (dummy : ℕ) : OracleGateCode → List GateCode
  | .query => []
  | .gate g => if !g.1 && g.2.1 then [(true, dummy, [])] else []

@[expose] def idleProgram (dummyBase : ℕ) : OracleCircuit → List GateCode
  | [] => []
  | g :: gs => idleBlock dummyBase g ++ idleProgram (dummyBase + 1) gs

private theorem onIdle_eq {width : ℕ} (L : ProgramLayout) (physical idle : Circuit width)
    (ψ : Qubits width) (quiet : L.IdleState ψ)
    (basis : ∀ x, L.Idle x → physical.eval (ket x) = idle.eval (ket x)) :
    physical.eval ψ = idle.eval ψ := by
  conv_lhs => rw [← sum_smul_ket ψ, map_sum]
  conv_rhs => rw [← sum_smul_ket ψ, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases atIdle : L.Idle x
  · simp only [map_smul, basis x atIdle]
  · simp only [quiet x atIdle, zero_smul, map_zero]

private theorem idle_alt {width : ℕ} (L : ProgramLayout) (dummy : Fin width)
    (selBefore : L.selector < dummy.val) (scratchBefore : L.scratch < dummy.val)
    (addrBefore : L.address ≤ dummy.val) (ψ : Qubits width) (quiet : L.IdleState ψ) :
    L.IdleState (Circuit.eval (Circuit.ofCodes width [(true,dummy.val,[])]) ψ) := by
  intro y notIdle
  conv_lhs => rw [← sum_smul_ket ψ, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro x _
  by_cases idle : L.Idle x
  · rw [hadamard_eval_ket]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro v _
    rw [ket_apply]
    have remains : L.Idle (Function.update x dummy v) := by
      have take (j : ℕ) (bound : j < dummy.val) :
          readBit (Function.update x dummy v) j = readBit x j := by
        have hj : j < width := bound.trans dummy.isLt
        rw [readBit_of_lt _ hj, readBit_of_lt _ hj]
        apply Function.update_of_ne
        exact fun same => by have eq := congrArg Fin.val same; change j = dummy.val at eq; omega
      exact ⟨(take _ selBefore).trans idle.1, (take _ scratchBefore).trans idle.2.1,
        fun j hj => (take j (hj.trans_le addrBefore)).trans (idle.2.2 j hj)⟩
    have different : y ≠ Function.update x dummy v := fun eq => notIdle (eq ▸ remains)
    simp [different]
  · simp [quiet x idle]

private theorem oneIdle {L : ProgramLayout} {sw k width i : ℕ}
    (layout : L.Valid sw k width) (index : i < k) (g : OracleGateCode)
    (good : g.WellFormed L.address L.response sw)
    (H : (Fin L.address → Bool) → Fin L.response → Bool) (ψ : Qubits width)
    (quiet : L.IdleState ψ) :
    Circuit.eval (OracleCircuit.toCircuit width H (guardedInstruction L i g)) ψ =
      Circuit.eval (Circuit.ofCodes width (idleBlock (L.dummyBase + i) g)) ψ := by
  apply onIdle_eq L _ _ ψ quiet
  intro x clean
  have sel : x ⟨L.selector, layout.selector_lt⟩ = false := by
    simpa only [readBit_of_lt _ layout.selector_lt] using clean.1
  cases g with
  | query =>
    have addr (j : Fin width) (hj : j.val < L.address) : x j = false :=
      (readBit_fin _ j).symm.trans (clean.2.2 _ hj)
    rw [guardedInstruction, guardedOracle_eval_ket layout H x addr]
    simp only [sel, Bool.false_and, dite_eq_ite, ite_self, Bool.xor_false, idleBlock,
      Circuit.ofCodes_nil, Circuit.eval_nil]
  | gate g =>
    have dark : L.scratch < L.dummyBase + i :=
      layout.dummyAfter.trans_le (Nat.le_add_right _ _)
    have dummyFits : L.dummyBase + i < width := by have := layout.fits; omega
    have scratchFits : L.scratch < width := dark.trans dummyFits
    have sr : x ⟨L.scratch, scratchFits⟩ = false := by
      simpa only [readBit_of_lt _ scratchFits] using clean.2.1
    rw [guardedInstruction, OracleCircuit.toCircuit_map_gate,
      guardedGate_eval_ket layout.scratchAfter dark dummyFits _ (shiftPhase_wellFormed layout.afterSource g good) _ sr]
    simp only [sel, Bool.false_eq_true, ite_false, shiftPhase, GateCode.shift, idleBlock]
    by_cases h : !g.1 && g.2.1 <;> simp [h]

private theorem oneIdle_preserves {L : ProgramLayout} {sw k width i : ℕ}
    (layout : L.Valid sw k width) (index : i < k) (g : OracleGateCode)
    (ψ : Qubits width) (quiet : L.IdleState ψ) :
    L.IdleState (Circuit.eval (Circuit.ofCodes width (idleBlock (L.dummyBase + i) g)) ψ) := by
  cases g with
  | query => simpa [idleBlock, Circuit.ofCodes_nil, Circuit.eval_nil] using quiet
  | gate g =>
    have db : L.dummyBase + i < width := by have := layout.fits; omega
    have s := layout.scratchAfter
    have d := layout.dummyAfter
    have a := layout.beforeSource
    have b := layout.afterSource
    by_cases h : !g.1 && g.2.1
    · simp only [idleBlock, ite_eq_left h]
      exact idle_alt L ⟨L.dummyBase + i,db⟩
        (by change L.selector < L.dummyBase + i; omega)
        (by change L.scratch < L.dummyBase + i; omega)
        (by change L.address ≤ L.dummyBase + i; omega) ψ quiet
    · simpa [idleBlock, h, Circuit.ofCodes_nil, Circuit.eval_nil] using quiet

/-- The whole disabled program is equivalent to an oracle-free circuit on
its disposable wires, including on states entangled with other registers. -/
theorem guardProgram_idle {L : ProgramLayout} {sw width : ℕ} (code : OracleCircuit)
    (layout : L.Valid sw code.length width)
    (good : ∀ g ∈ code, g.WellFormed L.address L.response sw)
    (H : (Fin L.address → Bool) → Fin L.response → Bool) (ψ : Qubits width)
    (quiet : L.IdleState ψ) :
    Circuit.eval (OracleCircuit.toCircuit width H (guardProgram L code)) ψ =
      Circuit.eval (Circuit.ofCodes width (idleProgram L.dummyBase code)) ψ := by
  induction code generalizing L ψ with
  | nil => simp [guardProgram, idleProgram, OracleCircuit.toCircuit, Circuit.ofCodes_nil, Circuit.eval_nil]
  | cons g gs ih =>
    let next := { L with dummyBase := L.dummyBase + 1 }
    have more : next.Valid sw gs.length width := {
      oracleFits := layout.oracleFits
      beforeSource := layout.beforeSource
      afterSource := layout.afterSource
      scratchAfter := layout.scratchAfter
      dummyAfter := by have := layout.dummyAfter; dsimp [next]; omega
      fits := by
        have h := layout.fits
        simp only [List.length_cons, next] at *
        omega }
    have headIndex : 0 < (g :: gs).length := by simp
    have headGood := good g (List.mem_cons_self ..)
    have tailGood : ∀ i ∈ gs, OracleGateCode.WellFormed next.address next.response sw i :=
      fun i hi => good i (List.mem_cons_of_mem _ hi)
    have head := oneIdle layout headIndex g headGood H ψ quiet
    have quietAfter := oneIdle_preserves layout headIndex g ψ quiet
    rw [guardProgram_cons, OracleCircuit.toCircuit_append, Circuit.eval_append, head]
    rw [idleProgram, Circuit.ofCodes_append, Circuit.eval_append]
    exact ih more tailGood H _ quietAfter

end EchoOT.NativeImplementation
