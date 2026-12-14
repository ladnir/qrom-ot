module

public import EchoOT.NativeImplementationActivationState

/-!
# Exact output placement of a native activation

After routing, the selected measured bits occupy the start of the private
command window and the selected retained bits occupy the whole fixed
memory window. The command copy keeps the measured bits at their original
locations until the private readout has completed.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Finset
open scoped BigOperators

/-- Classical native gates permute full amplitudes. No measurement or
renormalization occurs in a routing block. -/
theorem classicalAmplitude {width : ℕ} {gs : List GateCode} (wf : GateCode.IsClassical width gs)
    (ψ : Qubits width) (x : Fin width → Bool) :
    ((Circuit.ofCodes width gs).eval ψ).ofLp (GateCode.classicalRun gs x) = ψ.ofLp x := by
  classical
  have ketInj : Function.Injective (fun a : Fin width → Bool => ket a) := by
    intro a b h
    have eq := congrArg (fun (v : Qubits width) => v.ofLp a) h
    by_contra ne
    simp [ket_apply, ne] at eq
  have labelInj : Function.Injective (GateCode.classicalRun (m := width) gs) := by
    intro a b h
    apply ketInj
    apply (Circuit.ofCodes width gs).eval.injective
    simp [Circuit.eval_ofCodes_ket wf, h]
  have expanded : ψ = ∑ y : Fin width → Bool, ψ.ofLp y • ket y := by
    ext y
    simp [ket_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [expanded]
  simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket wf, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, labelInj.eq_iff, mul_ite, mul_one, mul_zero]
  simp

@[expose] def routeOutput {width : ℕ} (offset out mem cmd work : ℕ) (x : Fin width → Bool) :
    Fin width → Bool :=
  GateCode.classicalRun (swapBlocks (offset+out) mem work)
    (GateCode.classicalRun (copyCodes offset cmd out) x)

theorem routeOutput_mem {width offset out mem cmd work : ℕ}
    (before : offset+out+work ≤ mem) (separate : mem+work ≤ cmd)
    (fits : cmd+out ≤ width) (x : Fin width → Bool) (i : ℕ) (hi : i < work) :
    readBit (routeOutput offset out mem cmd work x) (mem+i) = readBit x (offset+out+i) := by
  unfold routeOutput
  rw [swapBlocks_run before (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, copyCodes_run (Or.inl (by omega)) fits,
    ite_eq_right (by omega), Bool.xor_false]

theorem routeOutput_cmd {width offset out mem cmd work : ℕ}
    (before : offset+out+work ≤ mem) (separate : mem+work ≤ cmd)
    (fits : cmd+out ≤ width) (x : Fin width → Bool) (i : ℕ) (hi : i < out) :
    readBit (routeOutput offset out mem cmd work x) (cmd+i) =
      (readBit x (cmd+i) ^^ readBit x (offset+i)) := by
  unfold routeOutput
  rw [swapBlocks_run before (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    copyCodes_run (Or.inl (by omega)) fits, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem routeOutput_eval_ket {width offset out mem cmd work : ℕ}
    (before : offset+out+work ≤ mem) (separate : mem+work ≤ cmd)
    (fits : cmd+out ≤ width) (x : Fin width → Bool) :
    (Circuit.ofCodes width (swapBlocks (offset+out) mem work)).eval
      ((Circuit.ofCodes width (copyCodes offset cmd out)).eval (ket x)) =
      ket (routeOutput offset out mem cmd work x) := by
  have copy := copyCodes_classical (width := width) (src := offset) (dst := cmd) (count := out)
    (Or.inl (by omega)) (by omega) fits
  rw [Circuit.eval_ofCodes_ket copy, Circuit.eval_ofCodes_ket (swapBlocks_classical before (by omega))]
  rfl

theorem routeOutput_amplitude {width offset out mem cmd work : ℕ}
    (before : offset+out+work ≤ mem) (separate : mem+work ≤ cmd)
    (fits : cmd+out ≤ width) (ψ : Qubits width) (x : Fin width → Bool) :
    ((Circuit.ofCodes width (swapBlocks (offset+out) mem work)).eval
      ((Circuit.ofCodes width (copyCodes offset cmd out)).eval ψ)).ofLp
        (routeOutput offset out mem cmd work x) = ψ.ofLp x := by
  unfold routeOutput
  rw [classicalAmplitude (swapBlocks_classical before (by omega)),
    classicalAmplitude (copyCodes_classical (Or.inl (by omega)) (by omega) fits)]

variable {O : Oracle}

/-- The concrete dimensions of the selected controller fit together in the
shared activation. The new private command has the original native output
length; the next quantum activation receives the original retained width. -/
theorem activation_route_geometry (A : Controller O) (cap : ℕ → ℕ)
    (n chosen width : ℕ) (hc : activationWidth A cap n ≤ width)
    (hw : (A.circuit.description n chosen).width ≤ cap n) :
    let off := (batchLayout A cap n 0).offset
    let out := (A.circuit.description n chosen).outputWidth
    let mem := batchWidth A cap n
    let cmd := activationCommand A cap n
    off + out = memoryStart .retained A cap n chosen ∧
    off + out + A.workspace n ≤ mem ∧ mem + A.workspace n ≤ cmd ∧ cmd + out ≤ width := by
  have blocks := A.output_width n chosen
  have valid := (A.circuit.wellFormed n chosen).output_le
  have prior := memoryStart_before .retained A cap n chosen hw
  dsimp only
  refine ⟨rfl, ?_, le_rfl, ?_⟩
  · simp only [memoryStart, batchWidth, batchLayout, batchRegisters] at prior ⊢
    omega
  · unfold activationWidth at hc
    omega

end EchoOT.NativeImplementation
