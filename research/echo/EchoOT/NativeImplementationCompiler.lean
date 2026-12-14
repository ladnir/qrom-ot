module

public import EchoOT.NativeImplementationOracle
public import EchoOT.NativeImplementationPhase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Compile a native instruction list under a retained classical flag

The original logical register is a contiguous block after the physical
oracle registers. Each instruction gets a fresh disposable wire for a
disabled Hadamard. All other disabled instructions act identically on the
logical register and restore the shared scratch.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

/-- Wires of the guarded instruction program. The logical wire block starts
at the offset, and consecutive Hadamard dummies start at the dummy base. -/
structure ProgramLayout where
  address : ℕ
  response : ℕ
  offset : ℕ
  selector : ℕ
  scratch : ℕ
  dummyBase : ℕ

enc_structure encProgramLayout : ProgramLayout where
  address : encUnary, response : encUnary, offset : encUnary, selector : encUnary,
  scratch : encUnary, dummyBase : encUnary

/-- Read the native gate code and guard it with a classical selector. On a
disabled Hadamard the dummy receives the gate. Source instructions are
well-formed, so their control lists have at most two elements. -/
@[expose] def guardedGate (sel scratch dummy : ℕ) (g : PhaseGateCode) : List PhaseGateCode :=
  let (phase, flag, target, controls) := g
  if phase then
    if controls.isEmpty then [(true, flag, target, [sel])]
    else conditionalPhase flag sel scratch target (controls.getD 0 0)
  else if flag then
    (dispatchHadamard sel dummy target).map (false, ·)
  else if controls.isEmpty then [(false, false, target, [sel])]
  else if controls.length == 1 then [(false, toffoliCode target sel (controls.getD 0 0))]
  else (conditionalToffoli sel scratch target (controls.getD 0 0) (controls.getD 1 0)).map (false, ·)

theorem guardedGate_length_le (sel scratch dummy : ℕ) (g : PhaseGateCode) :
    (guardedGate sel scratch dummy g).length ≤ 7 := by
  obtain ⟨p, h, t, cs⟩ := g
  cases p <;> cases h <;> simp [guardedGate]
  all_goals split_ifs <;> simp

@[expose] def shiftPhase (offset : ℕ) (g : PhaseGateCode) : PhaseGateCode :=
  (g.1, g.2.shift offset)

/-- Copy the logical query address into the physical zero register, route
its response into the logical target, and erase the physical address. -/
@[expose] def guardedOracle (L : ProgramLayout) : OracleCircuit :=
  let move := classicalInstructions (copyCodes L.offset 0 L.address)
  move ++ conditionalQuery L.address L.response L.selector (L.offset + L.address) ++ move

@[expose] def guardedInstruction (L : ProgramLayout) (i : ℕ) : OracleGateCode → OracleCircuit
  | .query => guardedOracle L
  | .gate g => (guardedGate L.selector L.scratch (L.dummyBase + i) (shiftPhase L.offset g)).map
      OracleGateCode.gate

@[expose] def guardProgram (L : ProgramLayout) (code : OracleCircuit) : OracleCircuit :=
  code.zipIdx.flatMap fun p => guardedInstruction L p.2 p.1

private theorem phaseInstructions_queries (gates : List PhaseGateCode) :
    OracleCircuit.queryCount (gates.map OracleGateCode.gate) = 0 := by
  simp [OracleCircuit.queryCount, List.countP_map, OracleGateCode.isQuery]

@[simp] theorem guardedOracle_queries (L : ProgramLayout) :
    (guardedOracle L).queryCount = 2 := by
  simp [guardedOracle, OracleCircuit.queryCount_append]

@[simp] theorem guardedOracle_length (L : ProgramLayout) :
    (guardedOracle L).length = 2 * (L.address + L.response) + 2 := by
  simp [guardedOracle, classicalInstructions]
  omega

theorem guardProgram_cons (L : ProgramLayout) (g : OracleGateCode) (gs : OracleCircuit) :
    guardProgram L (g :: gs) = guardedInstruction L 0 g ++
      guardProgram {L with dummyBase := L.dummyBase + 1} gs := by
  simp only [guardProgram, List.zipIdx_cons, Nat.zero_add, List.flatMap_cons]
  rw [List.zipIdx_succ, List.flatMap_map]
  congr 2
  funext p
  obtain ⟨g, i⟩ := p
  cases g <;> simp [guardedInstruction, guardedOracle, Nat.add_comm, Nat.add_left_comm]

theorem guardProgram_queries (L : ProgramLayout) (code : OracleCircuit) :
    (guardProgram L code).queryCount = 2 * code.queryCount := by
  induction code generalizing L with
  | nil => rfl
  | cons g gs ih =>
    rw [guardProgram_cons, OracleCircuit.queryCount_append, ih]
    cases g with
    | query =>
      have counts : OracleCircuit.queryCount (.query :: gs) = OracleCircuit.queryCount gs + 1 := by
        simp [OracleCircuit.queryCount, List.countP_cons, OracleGateCode.isQuery]
      rw [guardedInstruction, guardedOracle_queries, counts]
      omega
    | gate g =>
      have counts : OracleCircuit.queryCount (.gate g :: gs) = OracleCircuit.queryCount gs := by
        simp [OracleCircuit.queryCount, OracleGateCode.isQuery]
      simp only [guardedInstruction, phaseInstructions_queries, counts, Nat.zero_add]

/-- Each original oracle instruction costs two queries and at most
two copies of each address and response bit. Each other instruction expands
to at most seven elementary gates. -/
theorem guardProgram_length_le (L : ProgramLayout) (code : OracleCircuit) :
    (guardProgram L code).length ≤ max 7 (2 * (L.address + L.response) + 2) * code.length := by
  induction code generalizing L with
  | nil => simp [guardProgram]
  | cons g gs ih =>
    rw [guardProgram_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    have tailBound := ih {L with dummyBase := L.dummyBase + 1}
    have headBound : (guardedInstruction L 0 g).length ≤ max 7 (2 * (L.address + L.response) + 2) := by
      cases g with
      | query => simp [guardedInstruction]
      | gate g =>
        simpa [guardedInstruction] using
          (guardedGate_length_le L.selector L.scratch (L.dummyBase + 0) (shiftPhase L.offset g)).trans
            (le_max_left 7 (2 * (L.address + L.response) + 2))
    apply (Nat.add_le_add headBound tailBound).trans_eq
    exact Nat.add_comm _ _

section Generation

private theorem phaseTags_polytime :
    ComputableInPolyTime (fun gs : List GateCode => gs.map (false, ·))
      (encList encGateCode) (encList encPhaseGateCode) :=
  (ComputableTidilyInPolyTime.map ((ComputableInPolyTime.const false).prod
    (ComputableInPolyTime.id' (encIn := encGateCode))).tidy).computableInPolyTime

private theorem phaseList_polytime :
    ComputableInPolyTime (fun gs : List PhaseGateCode => gs.map OracleGateCode.gate)
      (encList encPhaseGateCode) (encList encOracleGateCode) :=
  (ComputableTidilyInPolyTime.map
    (OracleGateCode.computableInPolyTime_gate (ComputableInPolyTime.id' (encIn := encPhaseGateCode))).tidy
    ).computableInPolyTime

theorem guardedGate_polytime {X : Type} {enc : X ↪ List Bool} {sel scratch dummy : X → ℕ}
    {g : X → PhaseGateCode}
    (sTime : ComputableInPolyTime sel enc encUnary)
    (rTime : ComputableInPolyTime scratch enc encUnary)
    (dTime : ComputableInPolyTime dummy enc encUnary)
    (gTime : ComputableInPolyTime g enc encPhaseGateCode) :
    ComputableInPolyTime (fun x => guardedGate (sel x) (scratch x) (dummy x) (g x))
      enc (encList encPhaseGateCode) := by
  let C {T : Type} {out : T ↪ List Bool} (value : T) :
      ComputableInPolyTime (fun _ : X => value) enc out := ComputableInPolyTime.const value
  have flag := gTime.snd'.fst'
  have site := gTime.snd'.snd'.fst'
  have ctrls := gTime.snd'.snd'.snd'
  have empty := ((ComputableTidilyInPolyTime.listIsEmpty' encUnary).comp ctrls.tidy).computableInPolyTime
  have count := ComputableInPolyTime.length_list encUnary |>.comp ctrls
  have single := (ComputableTidilyInPolyTime.unary_beq count.tidy (C 1).tidy).computableInPolyTime
  have first := ComputableInPolyTime.listGetDWithInput ctrls (C 0) 0
  have second := ComputableInPolyTime.listGetDWithInput ctrls (C 1) 0
  have guard : ComputableInPolyTime (fun x => [sel x]) enc (encList encUnary) :=
    ComputableInPolyTime.cons' sTime (C [])
  have guardFirst : ComputableInPolyTime (fun x => [sel x, (g x).2.2.2.getD 0 0])
      enc (encList encUnary) := ComputableInPolyTime.cons' sTime (ComputableInPolyTime.cons' first (C []))
  have phase : ComputableInPolyTime
      (fun x => ((true, (g x).2.1, (g x).2.2.1, [sel x]) : PhaseGateCode)) enc encPhaseGateCode :=
    (C true).prod (flag.prod (site.prod guard))
  have notGate : ComputableInPolyTime
      (fun x => ((false, false, (g x).2.2.1, [sel x]) : PhaseGateCode)) enc encPhaseGateCode :=
    (C false).prod ((C false).prod (site.prod guard))
  have cnot : ComputableInPolyTime
      (fun x => ((false, toffoliCode (g x).2.2.1 (sel x) ((g x).2.2.2.getD 0 0)) : PhaseGateCode))
      enc encPhaseGateCode := (C false).prod ((C false).prod (site.prod guardFirst))
  exact ComputableInPolyTime.ite' gTime.fst'
    (ComputableInPolyTime.ite' empty (ComputableInPolyTime.cons' phase (C []))
      (conditionalPhase_polytime flag sTime rTime site first))
    (ComputableInPolyTime.ite' flag (phaseTags_polytime.comp (dispatchHadamard_polytime sTime dTime site))
      (ComputableInPolyTime.ite' empty (ComputableInPolyTime.cons' notGate (C []))
        (ComputableInPolyTime.ite' single (ComputableInPolyTime.cons' cnot (C []))
          (phaseTags_polytime.comp (conditionalToffoli_polytime sTime rTime site first second)))))

theorem shiftPhase_polytime {X : Type} {enc : X ↪ List Bool} {offset : X → ℕ}
    {g : X → PhaseGateCode}
    (offsetTime : ComputableInPolyTime offset enc encUnary)
    (gTime : ComputableInPolyTime g enc encPhaseGateCode) :
    ComputableInPolyTime (fun x => shiftPhase (offset x) (g x)) enc encPhaseGateCode := by
  have ctrls := gTime.snd'.snd'.snd'
  have addControl : ComputableInPolyTime (fun p : X × ℕ => p.2 + offset p.1)
      (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
      (offsetTime.comp (ComputableInPolyTime.fst _ _))
  have shifted := (ComputableTidilyInPolyTime.mapWithInput
    (f := fun x i => i + offset x) ctrls.tidy addControl.tidy).computableInPolyTime
  exact gTime.fst'.prod (gTime.snd'.fst'.prod
    ((ComputableInPolyTime.unary_add' gTime.snd'.snd'.fst' offsetTime).prod shifted))

private theorem guardedOracle_polytime {X : Type} {enc : X ↪ List Bool} {L : X → ProgramLayout}
    (layoutTime : ComputableInPolyTime L enc encProgramLayout) :
    ComputableInPolyTime (fun x => guardedOracle (L x)) enc (encList encOracleGateCode) := by
  have o := encProgramLayout_offset_polyTime layoutTime
  have a := encProgramLayout_address_polyTime layoutTime
  have b := encProgramLayout_response_polyTime layoutTime
  have sel := encProgramLayout_selector_polyTime layoutTime
  have move := classicalInstructions_polytime.comp (copyCodes_polytime o (ComputableInPolyTime.const 0) a)
  have query := conditionalQuery_polytime a b sel (ComputableInPolyTime.unary_add' o a)
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' move query) move

private def instructionGate : OracleGateCode → Option PhaseGateCode
  | .query => none
  | .gate g => some g

theorem guardedInstruction_polytime {X : Type} {enc : X ↪ List Bool}
    {L : X → ProgramLayout} {index : X → ℕ} {code : X → OracleGateCode}
    (layoutTime : ComputableInPolyTime L enc encProgramLayout)
    (indexTime : ComputableInPolyTime index enc encUnary)
    (codeTime : ComputableInPolyTime code enc encOracleGateCode) :
    ComputableInPolyTime (fun x => guardedInstruction (L x) (index x) (code x))
      enc (encList encOracleGateCode) := by
  have gateOpt : ComputableInPolyTime (fun x => instructionGate (code x)) enc
      (encOption encPhaseGateCode) := codeTime.of_enc_eq fun x => by cases code x <;> rfl
  have isGate := (ComputableTidilyInPolyTime.optionIsSome gateOpt.tidy).computableInPolyTime
  have action := (ComputableTidilyInPolyTime.optionGetDWithInput gateOpt.tidy
    (ComputableInPolyTime.const (false, false, 0, [])).tidy).computableInPolyTime
  have shifted := shiftPhase_polytime (encProgramLayout_offset_polyTime layoutTime) action
  have program := guardedGate_polytime (encProgramLayout_selector_polyTime layoutTime)
    (encProgramLayout_scratch_polyTime layoutTime)
    (ComputableInPolyTime.unary_add' (encProgramLayout_dummyBase_polyTime layoutTime) indexTime) shifted
  have selected := ComputableInPolyTime.ite' isGate (phaseList_polytime.comp program)
    (guardedOracle_polytime layoutTime)
  apply selected.of_enc_eq
  intro x
  cases h : code x <;> simp [guardedInstruction, instructionGate, h]

theorem guardProgram_polytime {X : Type} {enc : X ↪ List Bool}
    {L : X → ProgramLayout} {code : X → OracleCircuit}
    (layoutTime : ComputableInPolyTime L enc encProgramLayout)
    (codeTime : ComputableInPolyTime code enc (encList encOracleGateCode)) :
    ComputableInPolyTime (fun x => guardProgram (L x) (code x)) enc (encList encOracleGateCode) := by
  let element := encPair encOracleGateCode encUnary
  have numbered := (ComputableTidilyInPolyTime.zipIdx encOracleGateCode).comp codeTime.tidy
  have x := ComputableInPolyTime.fst enc element
  have item := ComputableInPolyTime.snd enc element
  have action := guardedInstruction_polytime (layoutTime.comp x) item.snd' item.fst'
  exact (ComputableTidilyInPolyTime.flatMapWithInput numbered
    (f := fun x (p : OracleGateCode × ℕ) => guardedInstruction (L x) p.2 p.1)
    action.tidy).computableInPolyTime

end Generation

end EchoOT.NativeImplementation
