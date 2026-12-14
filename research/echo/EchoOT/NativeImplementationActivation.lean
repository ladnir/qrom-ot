module

public import EchoOT.NativeImplementationOutput
public import EchoOT.NativeImplementationPadding

/-!
# Native activation of the wrapped controller

The activation routes the live private memory to the selected input, runs
the bounded native batch, copies the selected command, and retrieves the
retained state. Its two high blocks have fixed locations for a given
security parameter.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib Cslib.Quantum Turing.MultiTapeTM

variable {O : Oracle}

@[expose] def activationCommand (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  batchWidth A cap n + A.workspace n

@[expose] def activationWidth (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  activationCommand A cap n + cap n

@[expose] def activationProgram (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) : OracleCircuit :=
  classicalInstructions (controllerTransfers .input A cap n (batchWidth A cap n)) ++
    batchProgram A cap n ++
    classicalInstructions (controllerOutput A cap n (activationCommand A cap n)) ++
    classicalInstructions (controllerTransfers .retained A cap n (batchWidth A cap n))

theorem activationCommand_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (activationCommand A cap) encUnary encUnary :=
  ComputableInPolyTime.unary_add' (batchWidth_polytime A capTime) (workspace_polytime A)

theorem activationWidth_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (activationWidth A cap) encUnary encUnary :=
  ComputableInPolyTime.unary_add' (activationCommand_polytime A capTime) capTime

theorem activationProgram_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (activationProgram A cap) encUnary (encList encOracleGateCode) := by
  have mem := batchWidth_polytime A capTime
  have inMove := classicalInstructions_polytime.comp (controllerTransfers_polytime .input A capTime mem)
  have outMove := classicalInstructions_polytime.comp (controllerTransfers_polytime .retained A capTime mem)
  have cmd := classicalInstructions_polytime.comp
    (controllerOutput_polytime A capTime (activationCommand_polytime A capTime))
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' inMove
      (batchProgram_polytime A capTime)) cmd) outMove

@[simp] theorem activationProgram_queries (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) :
    (activationProgram A cap n).queryCount = (batchProgram A cap n).queryCount := by
  simp [activationProgram, OracleCircuit.queryCount_append]

theorem activationProgram_queryCharge (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) :
    (activationProgram A cap n).queryCount =
      2 * ((List.range (candidateCount A n)).map
        (fun i => (A.circuit.description n i).instructions.queryCount)).sum := by
  rw [activationProgram_queries]
  unfold batchProgram
  generalize List.range (candidateCount A n) = indices
  induction indices with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, OracleCircuit.queryCount_append, guardProgram_queries, ih,
      List.map_cons, List.sum_cons, Nat.mul_add]

private theorem gate_widen {a b w W : ℕ} (h : w ≤ W) {g : OracleGateCode}
    (hg : g.WellFormed a b w) : g.WellFormed a b W := by
  cases g with
  | query => exact Nat.le_trans hg h
  | gate gs =>
    rcases gs with ⟨phase, hadamard, t, cs⟩
    cases phase
    · cases hadamard
      · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) h⟩
      · exact ⟨lt_of_lt_of_le hg.1 h, hg.2⟩
    · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) h⟩

theorem activationProgram_wellFormed (A : Controller O) (cap : ℕ → ℕ)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (n : ℕ) (width : ℕ) (fit : activationWidth A cap n ≤ width) :
    ∀ g ∈ activationProgram A cap n, g.WellFormed (O.addressWidth n) (O.answerWidth n) width := by
  have hw : batchWidth A cap n ≤ width := by
    unfold activationWidth activationCommand at fit
    omega
  have hm : batchWidth A cap n + A.workspace n ≤ width := by
    unfold activationWidth activationCommand at fit
    omega
  have capWidth i hi := (Nat.le_add_right _ _).trans (bounded n i hi)
  have move (port : MemoryPort) :=
    classicalInstructions_wellFormed (a := O.addressWidth n) (b := O.answerWidth n)
    (controllerTransfers_classical port A cap n (batchWidth A cap n) width le_rfl hm capWidth)
  have cmd := classicalInstructions_wellFormed (a := O.addressWidth n) (b := O.answerWidth n)
    (controllerOutput_classical A cap n (activationCommand A cap n) width
      (Nat.le_add_right ..) fit capWidth)
  intro g hg
  simp only [activationProgram, List.mem_append] at hg
  rcases hg with ((hin | hbatch) | hcmd) | hout
  · exact move .input g hin
  · exact gate_widen hw (batchProgram_wellFormed A cap bounded n g hbatch)
  · exact cmd g hcmd
  · exact move .retained g hout

/-- The cost bound charges every instruction in the batch, including calls
inside disabled candidates, and both memory transfers. -/
theorem activation_resources (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧ ∀ n,
      activationWidth A cap n + (activationProgram A cap n).length ≤ cost n := by
  have hw := (activationWidth_polytime A capTime).polynomiallyBounded
  obtain ⟨scale, degree, bound⟩ := (activationProgram_polytime A capTime).polyBounded_length.exists_le
  have length (n : ℕ) : (activationProgram A cap n).length ≤ scale * (n + 1) ^ degree := by
    refine (length_le_length_encList encOracleGateCode _).trans ?_
    simpa [encUnary_apply] using bound n
  have poly : PolynomiallyBounded (fun n => scale * (n + 1) ^ degree) :=
    Budget.polynomiallyBounded ⟨scale,degree⟩
  exact ⟨fun n => activationWidth A cap n + scale * (n + 1) ^ degree, hw.add poly,
    fun n => Nat.add_le_add_left (length n) _⟩

theorem activationProgram_eval (A : Controller O) (cap : ℕ → ℕ) (n width : ℕ)
    (H : (Fin (O.addressWidth n) → Bool) → Fin (O.answerWidth n) → Bool)
    (ψ : Qubits width) :
    (OracleCircuit.toCircuit width H (activationProgram A cap n)).eval ψ =
      (Circuit.ofCodes width (controllerTransfers .retained A cap n (batchWidth A cap n))).eval
        ((Circuit.ofCodes width (controllerOutput A cap n (activationCommand A cap n))).eval
          ((OracleCircuit.toCircuit width H (batchProgram A cap n)).eval
            ((Circuit.ofCodes width (controllerTransfers .input A cap n (batchWidth A cap n))).eval ψ))) := by
  simp only [activationProgram, OracleCircuit.toCircuit_append, Circuit.eval_append,
    classicalInstructions_semantics]

end EchoOT.NativeImplementation
