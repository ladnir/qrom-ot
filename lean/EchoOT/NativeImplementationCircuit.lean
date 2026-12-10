module

public import EchoOT.NativeImplementationCopy

/-!
# Native terminal wiring

The same native oracle instruction list can be followed by a polynomially
generated list of reversible classical gates. The construction preserves all
oracle calls and gives a new uniform circuit family with the same input layout.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def classicalInstructions (gs : List GateCode) : OracleCircuit :=
  gs.map fun g => .gate (false, g)

@[simp] theorem classicalInstructions_queries (gs : List GateCode) :
    (classicalInstructions gs).queryCount = 0 := by
  simp [classicalInstructions, OracleCircuit.queryCount, List.countP_map, OracleGateCode.isQuery]

theorem classicalInstructions_polytime :
    ComputableInPolyTime classicalInstructions (encList encGateCode) (encList encOracleGateCode) := by
  apply ComputableInPolyTime.of_tidy
  apply ComputableTidilyInPolyTime.map
  apply ComputableInPolyTime.tidy
  apply OracleGateCode.computableInPolyTime_gate
  exact (ComputableInPolyTime.const false).prod ComputableInPolyTime.id'

theorem classicalInstructions_semantics {a b width : ℕ}
    (H : (Fin a → Bool) → Fin b → Bool) (gs : List GateCode) :
    OracleCircuit.toCircuit width H (classicalInstructions gs) = Circuit.ofCodes width gs := by
  change OracleCircuit.toCircuit width H (gs.map (OracleGateCode.gate ∘ (false, ·))) = _
  rw [← List.map_map, OracleCircuit.toCircuit_map_gate, Circuit.ofPhaseCodes_map]

theorem classicalInstructions_wellFormed {a b width : ℕ} {gs : List GateCode}
    (classical : GateCode.IsClassical width gs) :
    ∀ g ∈ classicalInstructions gs, g.WellFormed a b width := by
  intro g hg
  obtain ⟨code, mem, rfl⟩ := List.mem_map.mp hg
  exact (classical code mem).2

/-- Append the terminal wiring to each activation. The generator actually appends
the new gate list. It can also select a new measurement prefix within the same wires. -/
abbrev withTerminal
    (F : UniformOracleCircuitFamily) (gates : OracleInputSize → List GateCode)
    (out : OracleInputSize → ℕ)
    (gatesTime : ComputableInPolyTime gates encOracleInputSize (encList encGateCode))
    (outTime : ComputableInPolyTime out encOracleInputSize encUnary)
    (classical : ∀ n l, GateCode.IsClassical (F.description n l).width (gates ⟨n,l⟩))
    (outputFits : ∀ n l, out ⟨n,l⟩ ≤ (F.description n l).width) :
    UniformOracleCircuitFamily where
  description n l :=
    let D := F.description n l
    { D with outputWidth := out ⟨n,l⟩
             instructions := D.instructions ++ classicalInstructions (gates ⟨n,l⟩) }
  computableInPolyTime_description := by
    have instructionsTime := classicalInstructions_polytime.comp gatesTime
    have oldTime := F.computableInPolyTime_description
    exact encOracleCircuitDescription_mk_polyTime
      (encOracleCircuitDescription_width_polyTime oldTime)
      (encOracleCircuitDescription_queryWidth_polyTime oldTime)
      (encOracleCircuitDescription_responseWidth_polyTime oldTime)
      (encOracleCircuitDescription_quantumInputWidth_polyTime oldTime)
      outTime
      (ComputableInPolyTime.listAppend'
        (encOracleCircuitDescription_instructions_polyTime oldTime) instructionsTime)
  wellFormed n l := by
    have h := F.wellFormed n l
    refine ⟨h.input_le, h.query_le, outputFits n l, ?_⟩
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h.instructions g hg
    · exact classicalInstructions_wellFormed (classical n l) g hg

theorem withTerminal_queries
    (F : UniformOracleCircuitFamily) (gates : OracleInputSize → List GateCode)
    (out : OracleInputSize → ℕ)
    (gatesTime : ComputableInPolyTime gates encOracleInputSize (encList encGateCode))
    (outTime : ComputableInPolyTime out encOracleInputSize encUnary)
    (classical : ∀ n l, GateCode.IsClassical (F.description n l).width (gates ⟨n,l⟩))
    (outputFits : ∀ n l, out ⟨n,l⟩ ≤ (F.description n l).width) (n l : ℕ) :
    ((withTerminal F gates out gatesTime outTime classical outputFits).description n l).instructions.queryCount =
      (F.description n l).instructions.queryCount := by
  simp [OracleCircuit.queryCount_append]

theorem withTerminal_run
    (F : UniformOracleCircuitFamily) (gates : OracleInputSize → List GateCode)
    (out : OracleInputSize → ℕ)
    (gatesTime : ComputableInPolyTime gates encOracleInputSize (encList encGateCode))
    (outTime : ComputableInPolyTime out encOracleInputSize encUnary)
    (classical : ∀ n l, GateCode.IsClassical (F.description n l).width (gates ⟨n,l⟩))
    (outputFits : ∀ n l, out ⟨n,l⟩ ≤ (F.description n l).width) (n : ℕ) (x : List Bool)
    (H : (Fin (F.description n x.length).queryWidth → Bool) →
      Fin (F.description n x.length).responseWidth → Bool)
    (ψ : Qubits (F.description n x.length).quantumInputWidth) :
    (withTerminal F gates out gatesTime outTime classical outputFits).run n x H ψ =
      Circuit.eval (Circuit.ofCodes (F.description n x.length).width (gates ⟨n,x.length⟩))
        (F.run n x H ψ) := by
  let G := withTerminal F gates out gatesTime outTime classical outputFits
  have initial : G.initialState n x ψ = F.initialState n x ψ := by
    rw [G.initialState_apply n x ψ, F.initialState_apply n x ψ]
  rw [G.run_apply n x H ψ, initial, F.run_apply n x H ψ]
  change (OracleCircuit.toCircuit _ H
    ((F.description n x.length).instructions ++ classicalInstructions (gates ⟨n,x.length⟩))).eval
      (F.initialState n x ψ) = _
  rw [OracleCircuit.toCircuit_append, classicalInstructions_semantics, Circuit.eval_append]

/-- Save the adversary's prefix to retained clean wires, then emit a private
readout with that same word shifted by two wires to make room for its tag. -/
@[expose] def privateReadoutCodes (dst count : ℕ) : List GateCode :=
  copyCodes 0 dst count ++ copyCodes dst 0 count ++ copyCodes dst 2 count ++ [(false, 1, [])]

@[simp] theorem privateReadoutCodes_length (dst count : ℕ) :
    (privateReadoutCodes dst count).length = 3 * count + 1 := by
  simp [privateReadoutCodes]
  omega

theorem privateReadoutCodes_polytime {X : Type} {enc : X ↪ List Bool} {dst count : X → ℕ}
    (dstTime : ComputableInPolyTime dst enc encUnary)
    (countTime : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => privateReadoutCodes (dst x) (count x)) enc (encList encGateCode) := by
  have before := copyCodes_polytime (ComputableInPolyTime.const 0) dstTime countTime
  have clear := copyCodes_polytime dstTime (ComputableInPolyTime.const 0) countTime
  have shift := copyCodes_polytime dstTime (ComputableInPolyTime.const 2) countTime
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' before clear) shift)
    (ComputableInPolyTime.const [(false, 1, [])])

theorem privateReadoutCodes_classical {width dst count : ℕ} (separate : count + 2 ≤ dst)
    (fits : dst + count ≤ width) : GateCode.IsClassical width (privateReadoutCodes dst count) := by
  have start := copyCodes_classical (src := 0) (dst := dst) (count := count) (width := width)
    (Or.inl (by omega)) (by omega) fits
  have clear := copyCodes_classical (src := dst) (dst := 0) (count := count) (width := width)
    (Or.inr (by omega)) fits (by omega)
  have shift := copyCodes_classical (src := dst) (dst := 2) (count := count) (width := width)
    (Or.inr (by omega)) fits (by omega)
  intro g hg
  simp only [privateReadoutCodes, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((h | h) | h) | h
  · exact start g h
  · exact clear g h
  · exact shift g h
  · subst g
    have one : 1 < width := by omega
    simp [GateCode.WellFormed, one]

theorem privateReadoutCodes_run {width dst count : ℕ} (separate : count + 2 ≤ dst)
    (fits : dst + count ≤ width) (x : Fin width → Bool)
    (saveClean : ∀ i < count, readBit x (dst + i) = false)
    (padClean : ∀ j, count ≤ j → j < count + 2 → readBit x j = false) :
    let y := GateCode.classicalRun (privateReadoutCodes dst count) x
    readBit y 0 = false ∧ readBit y 1 = true ∧
      (∀ i < count, readBit y (2 + i) = readBit x i) ∧
      (∀ i < count, readBit y (dst + i) = readBit x i) ∧
      ∀ j, count + 2 ≤ j → (j < dst ∨ dst + count ≤ j) → readBit y j = readBit x j := by
  let y₁ := GateCode.classicalRun (copyCodes 0 dst count) x
  let y₂ := GateCode.classicalRun (copyCodes dst 0 count) y₁
  let y₃ := GateCode.classicalRun (copyCodes dst 2 count) y₂
  let flip : GateCode := (false, 1, [])
  have save (i : ℕ) (hi : i < count) : readBit y₁ (dst + i) = readBit x i := by
    have here : dst ≤ dst + i ∧ dst + i < dst + count := by omega
    rw [copyCodes_run (Or.inl (by omega)) fits, ite_eq_left here, saveClean i hi]
    simp
  have old (j : ℕ) (h : j < dst ∨ dst + count ≤ j) : readBit y₁ j = readBit x j := by
    have outside : ¬(dst ≤ j ∧ j < dst + count) := by omega
    rw [copyCodes_run (Or.inl (by omega)) fits, ite_eq_right outside, Bool.xor_false]
  have clear (j : ℕ) (hj : j < count + 2) : readBit y₂ j = false := by
    have outside : j < dst ∨ dst + count ≤ j := Or.inl (by omega)
    rw [copyCodes_run (Or.inr (by omega)) (by omega), old j outside]
    by_cases h : j < count
    · rw [ite_eq_left (by simpa using h), Nat.sub_zero, save j h, Bool.xor_self]
    · rw [ite_eq_right (by simpa using h), Bool.xor_false, padClean j (by omega) hj]
  have stay₂ (j : ℕ) (hj : count ≤ j) : readBit y₂ j = readBit y₁ j := by
    rw [copyCodes_run (Or.inr (by omega)) (by omega), ite_eq_right (by omega), Bool.xor_false]
  have stay₃ (j : ℕ) (hj : j < 2 ∨ count + 2 ≤ j) : readBit y₃ j = readBit y₂ j := by
    rw [copyCodes_run (Or.inr (by omega)) (by omega), ite_eq_right (by omega), Bool.xor_false]
  have shift (i : ℕ) (hi : i < count) : readBit y₃ (2 + i) = readBit x i := by
    rw [copyCodes_run (Or.inr (by omega)) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      clear _ (by omega), Bool.false_xor, stay₂ _ (by omega), save i hi]
  have flag (j : ℕ) : readBit (GateCode.classicalStep flip y₃) j =
      (readBit y₃ j ^^ decide (j = 1)) := by
    have one : 1 < width := by omega
    simp [flip, GateCode.readBit_classicalStep, one]
  simp only [privateReadoutCodes, GateCode.classicalRun_append]
  change readBit (GateCode.classicalStep flip y₃) 0 = false ∧
    readBit (GateCode.classicalStep flip y₃) 1 = true ∧
    (∀ i < count, readBit (GateCode.classicalStep flip y₃) (2 + i) = readBit x i) ∧
    (∀ i < count, readBit (GateCode.classicalStep flip y₃) (dst + i) = readBit x i) ∧
    ∀ j, count + 2 ≤ j → (j < dst ∨ dst + count ≤ j) →
      readBit (GateCode.classicalStep flip y₃) j = readBit x j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [flag, stay₃ 0 (Or.inl (by decide)), clear 0 (by omega)]
    decide
  · rw [flag, stay₃ 1 (Or.inl (by decide)), clear 1 (by omega)]
    decide
  · intro i hi
    rw [flag, shift i hi]
    simp [show 2 + i ≠ 1 by omega]
  · intro i hi
    rw [flag, stay₃ _ (Or.inr (by omega)), stay₂ _ (by omega), save i hi]
    simp [show dst + i ≠ 1 by omega]
  · intro j hj outside
    rw [flag, stay₃ _ (Or.inr hj), stay₂ _ (by omega), old j outside]
    simp [show j ≠ 1 by omega]

/-- Compile private readout of an entire measured prefix from an existing
native family. The layout reserves a clean save block and two extra prefix
wires. Well-formedness and polynomial generation are checked in this constructor. -/
abbrev withPrivateReadout (F : UniformOracleCircuitFamily) (dst : OracleInputSize → ℕ)
    (dstTime : ComputableInPolyTime dst encOracleInputSize encUnary)
    (separate : ∀ n l, (F.description n l).outputWidth + 2 ≤ dst ⟨n,l⟩)
    (fits : ∀ n l, dst ⟨n,l⟩ + (F.description n l).outputWidth ≤ (F.description n l).width) :
    UniformOracleCircuitFamily := by
  let output (s : OracleInputSize) := (F.description s.securityParameter s.classicalInputLength).outputWidth
  have outputTime := encOracleCircuitDescription_outputWidth_polyTime F.computableInPolyTime_description
  exact withTerminal F (fun s => privateReadoutCodes (dst s) (output s))
    (fun s => output s + 2) (privateReadoutCodes_polytime dstTime outputTime)
    (ComputableInPolyTime.unary_add' outputTime (ComputableInPolyTime.const 2))
    (fun n l => privateReadoutCodes_classical (separate n l) (fits n l))
    (fun n l => by have := separate n l; have := fits n l; dsimp [output]; omega)

theorem privateReadoutCodes_decodes {width dst count : ℕ} (separate : count + 2 ≤ dst)
    (fits : dst + count ≤ width) (x : Fin width → Bool)
    (saveClean : ∀ i < count, readBit x (dst + i) = false)
    (padClean : ∀ j, count ≤ j → j < count + 2 → readBit x j = false) :
    LocalUC.SideAction.decode (List.ofFn fun i : Fin (count + 2) =>
      readBit (GateCode.classicalRun (privateReadoutCodes dst count) x) i.val) = .invalid := by
  obtain ⟨zero, one, _, _, _⟩ := privateReadoutCodes_run separate fits x saveClean padClean
  rw [List.ofFn_succ, List.ofFn_succ]
  change LocalUC.SideAction.decode
    (readBit (GateCode.classicalRun (privateReadoutCodes dst count) x) 0 ::
      readBit (GateCode.classicalRun (privateReadoutCodes dst count) x) 1 :: _) = .invalid
  rw [zero, one, LocalUC.SideAction.decode_private]

end EchoOT.NativeImplementation
