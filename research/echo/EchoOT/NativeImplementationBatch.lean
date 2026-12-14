module

public import EchoOT.NativeImplementationIdle

/-!
# A shared layout for all native receive lengths

The wrapper reserves one logical register, one enable flag per possible
receive length, and disjoint disposable wires for each native program.
All candidate code is generated and charged before reading the branch.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib Cslib.Quantum Turing.MultiTapeTM

variable {O : LocalUC.Oracle}

@[expose] def candidateCount (A : Controller O) (n : ℕ) : ℕ := A.receive.eval n + 2

@[expose] def batchRegisters (A : Controller O) (n : ℕ) : ℕ × ℕ :=
  let D := A.circuit.description n 0
  (D.queryWidth, D.responseWidth)

@[expose] def batchLayout (A : Controller O) (cap : ℕ → ℕ) (n i : ℕ) : ProgramLayout :=
  let (a,b) := batchRegisters A n
  let offset := a + b
  let select := offset + cap n
  let scratch := select + candidateCount A n
  { address := a
    response := b
    offset := offset
    selector := select + i
    scratch := scratch
    dummyBase := scratch + 1 + i * cap n }

@[expose] def batchWidth (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  (batchLayout A cap n (candidateCount A n)).dummyBase

@[expose] def batchProgram (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) : OracleCircuit :=
  (List.range (candidateCount A n)).flatMap fun i =>
    guardProgram (batchLayout A cap n i) (A.circuit.description n i).instructions

theorem batch_caps (A : Controller O) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧ PolynomiallyBounded cap ∧
      ∀ n i, i < candidateCount A n →
        (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n := by
  have lenPoly : PolynomiallyBounded (candidateCount A) :=
    A.receive.polynomiallyBounded.add (PolynomiallyBounded.const 2)
  obtain ⟨cap, time, poly, h⟩ := A.circuit.exists_computable_resource_bound lenPoly
  exact ⟨cap, time, poly, fun n i hi => h n i hi.le⟩

theorem batchLayout_valid (A : Controller O) (cap : ℕ → ℕ) (n i : ℕ)
    (index : i < candidateCount A n)
    (bounded : (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n) :
    (batchLayout A cap n i).Valid (A.circuit.description n i).width
      (A.circuit.description n i).instructions.length (batchWidth A cap n) := by
  have oracle := (A.circuit.wellFormed n i).query_le
  rw [A.query_width n i, A.answer_width n i, ← A.query_width n 0, ← A.answer_width n 0] at oracle
  refine ⟨oracle, le_rfl, ?_, ?_, ?_, ?_⟩
  · simp only [batchLayout, batchRegisters]
    omega
  · simp only [batchLayout, batchRegisters]
    omega
  · simp only [batchLayout, batchRegisters]
    omega
  · have comp : i + 1 ≤ candidateCount A n := Nat.succ_le_of_lt index
    have multiply := Nat.mul_le_mul_right (cap n) comp
    simp only [batchLayout, batchRegisters, batchWidth, Nat.add_mul, Nat.one_mul] at *
    omega

theorem batchProgram_wellFormed (A : Controller O) (cap : ℕ → ℕ)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (n : ℕ) :
    ∀ g ∈ batchProgram A cap n, g.WellFormed (O.addressWidth n) (O.answerWidth n) (batchWidth A cap n) := by
  intro g hg
  obtain ⟨i, hi, gm⟩ := List.mem_flatMap.mp hg
  have index := List.mem_range.mp hi
  have layout := batchLayout_valid A cap n i index (bounded n i index)
  have good := (A.circuit.wellFormed n i).instructions
  rw [A.query_width n i, A.answer_width n i] at good
  have equalAddr : (batchLayout A cap n i).address = O.addressWidth n := A.query_width n 0
  have equalResp : (batchLayout A cap n i).response = O.answerWidth n := A.answer_width n 0
  rw [← equalAddr, ← equalResp] at good ⊢
  exact guardProgram_wellFormed _ layout good g gm

theorem candidateCount_polytime (A : Controller O) :
    ComputableInPolyTime (candidateCount A) encUnary encUnary := by
  unfold candidateCount Budget.eval
  fun_prop

theorem batchRegisters_polytime (A : Controller O) :
    ComputableInPolyTime (batchRegisters A) encUnary (encPair encUnary encUnary) := by
  have size : ComputableInPolyTime (fun n => (⟨n,0⟩ : OracleInputSize)) encUnary encOracleInputSize :=
    encOracleInputSize_mk_polyTime ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have d := A.circuit.computableInPolyTime_description.comp size
  exact (encOracleCircuitDescription_queryWidth_polyTime d).prod
    (encOracleCircuitDescription_responseWidth_polyTime d)

theorem batchLayout_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × ℕ => batchLayout A cap p.1 p.2)
      (encPair encUnary encUnary) encProgramLayout := by
  have first := ComputableInPolyTime.fst encUnary encUnary
  have second := ComputableInPolyTime.snd encUnary encUnary
  have arity := (batchRegisters_polytime A).comp first
  have offset := ComputableInPolyTime.unary_add' arity.fst' arity.snd'
  have bound := capTime.comp first
  have slots := (candidateCount_polytime A).comp first
  have select := ComputableInPolyTime.unary_add' offset bound
  have scratch := ComputableInPolyTime.unary_add' select slots
  have indexBase := ComputableInPolyTime.unary_mul' second bound
  have dummyBase := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' scratch (ComputableInPolyTime.const 1)) indexBase
  exact encProgramLayout_mk_polyTime arity.fst' arity.snd' offset
    (ComputableInPolyTime.unary_add' select second) scratch dummyBase

theorem batchWidth_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (batchWidth A cap) encUnary encUnary :=
  encProgramLayout_dummyBase_polyTime ((batchLayout_polytime A capTime).comp
    (ComputableInPolyTime.id'.prod (candidateCount_polytime A)))

theorem batchProgram_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (batchProgram A cap) encUnary (encList encOracleGateCode) := by
  have ranges := ComputableTidilyInPolyTime.range.comp (candidateCount_polytime A).tidy
  have size : ComputableInPolyTime (fun p : ℕ × ℕ => (⟨p.1,p.2⟩ : OracleInputSize))
      (encPair encUnary encUnary) encOracleInputSize :=
    encOracleInputSize_mk_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have d := A.circuit.computableInPolyTime_description.comp size
  have code := encOracleCircuitDescription_instructions_polyTime d
  have each := guardProgram_polytime (batchLayout_polytime A capTime) code
  exact (ComputableTidilyInPolyTime.flatMapWithInput ranges
    (f := fun n i => guardProgram (batchLayout A cap n i) (A.circuit.description n i).instructions)
    each.tidy).computableInPolyTime

/-- The width and total instruction count of the entire padded native batch
are polynomial in the security parameter, independent of the environment. -/
theorem batch_resources (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧ ∀ n,
      batchWidth A cap n + (batchProgram A cap n).length ≤ cost n := by
  have hw := (batchWidth_polytime A capTime).polynomiallyBounded
  have hp := (batchProgram_polytime A capTime).polyBounded_length
  obtain ⟨scale, degree, bound⟩ := hp.exists_le
  have approx : ∀ n, (batchProgram A cap n).length ≤ scale * (n + 1) ^ degree := by
    intro n
    refine (length_le_length_encList encOracleGateCode _).trans ?_
    simpa [encUnary_apply] using bound n
  let cost := fun n => batchWidth A cap n + scale * (n + 1) ^ degree
  have base : PolynomiallyBounded (fun n => scale * (n + 1) ^ degree) :=
    (Budget.polynomiallyBounded ⟨scale,degree⟩)
  exact ⟨cost, hw.add base, fun n => Nat.add_le_add_left (approx n) _⟩

end EchoOT.NativeImplementation
