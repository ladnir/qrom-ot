module

public import EchoOT.NativeImplementationActivation

/-!
# Assemble native activation with preparation and readout

The prepared register can be produced by a uniform circuit of the same
physical width. The activation is attached using native codes, then final
reversible wiring selects the measured prefix.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM

variable {O : Oracle}

abbrev withActivation
    (A : Controller O) (F : UniformOracleCircuitFamily) (cap : ℕ → ℕ)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (fits : ∀ n l, activationWidth A cap n ≤ (F.description n l).width)
    (addr : ∀ n l, (F.description n l).queryWidth = O.addressWidth n)
    (answer : ∀ n l, (F.description n l).responseWidth = O.answerWidth n) :
    UniformOracleCircuitFamily where
  description n l :=
    let D := F.description n l
    { D with instructions := D.instructions ++ activationProgram A cap n }
  computableInPolyTime_description := by
    have old := F.computableInPolyTime_description
    have nTime : ComputableInPolyTime (fun x : OracleInputSize => x.securityParameter)
        encOracleInputSize encUnary := encOracleInputSize_securityParameter_polyTime ComputableInPolyTime.id'
    exact encOracleCircuitDescription_mk_polyTime
      (encOracleCircuitDescription_width_polyTime old)
      (encOracleCircuitDescription_queryWidth_polyTime old)
      (encOracleCircuitDescription_responseWidth_polyTime old)
      (encOracleCircuitDescription_quantumInputWidth_polyTime old)
      (encOracleCircuitDescription_outputWidth_polyTime old)
      (ComputableInPolyTime.listAppend'
        (encOracleCircuitDescription_instructions_polyTime old) ((activationProgram_polytime A capTime).comp nTime))
  wellFormed n l := by
    have old := F.wellFormed n l
    refine ⟨old.input_le, old.query_le, old.output_le, ?_⟩
    intro g hg
    rcases List.mem_append.mp hg with pre | core
    · exact old.instructions g pre
    · rw [addr n l, answer n l]
      exact activationProgram_wellFormed A cap bounded n _ (fits n l) g core

theorem withActivation_run
    (A : Controller O) (F : UniformOracleCircuitFamily) (cap : ℕ → ℕ)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (fits : ∀ n l, activationWidth A cap n ≤ (F.description n l).width)
    (addr : ∀ n l, (F.description n l).queryWidth = O.addressWidth n)
    (answer : ∀ n l, (F.description n l).responseWidth = O.answerWidth n)
    (n : ℕ) (x : Word)
    (H : (Fin (F.description n x.length).queryWidth → Bool) →
      Fin (F.description n x.length).responseWidth → Bool)
    (ψ : Qubits (F.description n x.length).quantumInputWidth) :
    (withActivation A F cap capTime bounded fits addr answer).run n x H ψ =
      (OracleCircuit.toCircuit (F.description n x.length).width H (activationProgram A cap n)).eval
        (F.run n x H ψ) := by
  let G := withActivation A F cap capTime bounded fits addr answer
  have initial : G.initialState n x ψ = F.initialState n x ψ := by
    rw [G.initialState_apply n x ψ, F.initialState_apply n x ψ]
  rw [G.run_apply n x H ψ, initial, F.run_apply n x H ψ]
  change (OracleCircuit.toCircuit _ H
    ((F.description n x.length).instructions ++ activationProgram A cap n)).eval _ = _
  rw [OracleCircuit.toCircuit_append, Circuit.eval_append]

end EchoOT.NativeImplementation
