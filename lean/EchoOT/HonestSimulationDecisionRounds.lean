module

public import EchoOT.HonestSimulationDecisionScript
public import EchoOT.NativeImplementationActivation

/-!
# Native rounds built from compiled word routines and the real controller

The ordinary LWE witness concatenates bounded rounds in one physical
register. Each round surrounds either a trusted lookup or an actual
controller activation with reversible ordinary word code. Generating a
round takes its time index as input and never examines a quantum history.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC NativeImplementation Cslib.Quantum Turing.MultiTapeTM

abbrev SlotIndex := OracleInputSize × ℕ

@[expose] def slotIndexCode : SlotIndex ↪ List Bool := encPair encOracleInputSize encUnary

/-- A uniform block of ordinary reversible word computation. Copies before
and after the block choose physical input/output windows for the same
logical word and retain the branch history. -/
structure SlotWords (width : SlotIndex → ℕ) where
  inputLen : SlotIndex → ℕ
  outputLen : SlotIndex → ℕ
  work : SlotIndex × Word → Word
  inputTime : ComputableInPolyTime inputLen slotIndexCode encUnary
  outputTime : ComputableInPolyTime outputLen slotIndexCode encUnary
  workTime : ComputableInPolyTime work (encPair slotIndexCode encBits) encBits
  compiled : ClassicalBlock slotIndexCode inputLen outputLen work
  offset : SlotIndex → ℕ
  offsetTime : ComputableInPolyTime offset slotIndexCode encUnary
  fits : ∀ j, offset j + (compiled.width j + outputLen j) ≤ width j
  load : SlotIndex → List GateCode
  save : SlotIndex → List GateCode
  loadTime : ComputableInPolyTime load slotIndexCode (encList encGateCode)
  saveTime : ComputableInPolyTime save slotIndexCode (encList encGateCode)
  loadClassical : ∀ j, GateCode.IsClassical (width j) (load j)
  saveClassical : ∀ j, GateCode.IsClassical (width j) (save j)

namespace SlotWords
variable {width : SlotIndex → ℕ} (L : SlotWords width)

@[expose] def codes (j : SlotIndex) : List GateCode :=
  L.load j ++ (L.compiled.contiguous j).map (GateCode.shift (L.offset j)) ++ L.save j

theorem codes_polytime : ComputableInPolyTime L.codes slotIndexCode (encList encGateCode) := by
  let enc := encPair slotIndexCode encGateCode
  have fst := ComputableInPolyTime.fst slotIndexCode encGateCode
  have snd := ComputableInPolyTime.snd slotIndexCode encGateCode
  have input : ComputableInPolyTime (fun p : SlotIndex × GateCode => (false,p.2)) enc encPhaseGateCode :=
    (ComputableInPolyTime.const false).prod snd
  have shift := (shiftPhase_polytime (L.offsetTime.comp fst) input).snd'
  have all := ComputableInPolyTime.mapWithInput L.compiled.contiguous_polytime
    (f := fun j g => g.shift (L.offset j)) shift
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' L.loadTime all) L.saveTime

theorem codes_classical (j : SlotIndex) : GateCode.IsClassical (width j) (L.codes j) := by
  intro g hg
  simp only [codes, List.mem_append] at hg
  rcases hg with (load | inBlock) | save
  · exact L.loadClassical j g load
  · obtain ⟨g, valid, rfl⟩ := List.mem_map.mp inBlock
    obtain ⟨noH, inside⟩ := L.compiled.contiguous_classical j g valid
    exact ⟨noH, inside.shift (L.fits j)⟩
  · exact L.saveClassical j g save

end SlotWords

/-- One actual native round with a separately verified oracle operation.
All nonoracle work is implemented by the native reversible compiler. -/
structure SlotLayout (width addr answer : SlotIndex → ℕ) where
  before : SlotWords width
  after : SlotWords width
  active : SlotIndex → OracleCircuit
  activeTime : ComputableInPolyTime active slotIndexCode (encList encOracleGateCode)
  activeValid : ∀ j g, g ∈ active j → g.WellFormed (addr j) (answer j) (width j)

namespace SlotLayout
variable {width addr answer : SlotIndex → ℕ} (L : SlotLayout width addr answer)

@[expose] def code (j : SlotIndex) : OracleCircuit :=
  classicalInstructions (L.before.codes j) ++ L.active j ++ classicalInstructions (L.after.codes j)

theorem code_polytime : ComputableInPolyTime L.code slotIndexCode (encList encOracleGateCode) :=
  ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (classicalInstructions_polytime.comp L.before.codes_polytime) L.activeTime)
    (classicalInstructions_polytime.comp L.after.codes_polytime)

theorem code_wellFormed (j : SlotIndex) (g : OracleGateCode) (mem : g ∈ L.code j) :
    g.WellFormed (addr j) (answer j) (width j) := by
  simp only [code, List.mem_append] at mem
  rcases mem with (pre | active) | post
  · exact classicalInstructions_wellFormed (L.before.codes_classical j) g pre
  · exact L.activeValid j g active
  · exact classicalInstructions_wellFormed (L.after.codes_classical j) g post

theorem code_eval (j : SlotIndex) (H : (Fin (addr j) → Bool) → Fin (answer j) → Bool) (v : Qubits (width j)) :
    (OracleCircuit.toCircuit (width j) H (L.code j)).eval v =
      (Circuit.ofCodes (width j) (L.after.codes j)).eval
        ((OracleCircuit.toCircuit (width j) H (L.active j)).eval
          ((Circuit.ofCodes (width j) (L.before.codes j)).eval v)) := by
  simp only [code, OracleCircuit.toCircuit_append, Circuit.eval_append, classicalInstructions_semantics]

@[simp] theorem code_queryCharge (j : SlotIndex) : (L.code j).queryCount = (L.active j).queryCount := by
  simp [code, OracleCircuit.queryCount_append]

end SlotLayout

/-- Real selected native activation surrounded by word routines. The active
piece is the wrapped controller's actual generated circuit, on the original
unchanged oracle. -/
abbrev activationRound {O : Oracle} (A : Controller O) (cap : ℕ → ℕ)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    {width : SlotIndex → ℕ} (before after : SlotWords width)
    (fits : ∀ j, activationWidth A cap j.1.securityParameter ≤ width j) :
    SlotLayout width
      (fun j => O.addressWidth j.1.securityParameter)
      (fun j => O.answerWidth j.1.securityParameter) where
  before := before
  after := after
  active j := activationProgram A cap j.1.securityParameter
  activeTime := (activationProgram_polytime A capTime).comp
    (encOracleInputSize_securityParameter_polyTime (ComputableInPolyTime.fst encOracleInputSize encUnary))
  activeValid j := activationProgram_wellFormed A cap bounded j.1.securityParameter (width j) (fits j)

/-- Real trusted lookup round surrounded by word routines. The two physical
queries both use the same external native oracle and leave its prefix clean. -/
abbrev lookupRound {width addr answer src dst flag : SlotIndex → ℕ} (before after : SlotWords width)
    (aTime : ComputableInPolyTime addr slotIndexCode encUnary)
    (bTime : ComputableInPolyTime answer slotIndexCode encUnary)
    (sTime : ComputableInPolyTime src slotIndexCode encUnary)
    (dTime : ComputableInPolyTime dst slotIndexCode encUnary)
    (fTime : ComputableInPolyTime flag slotIndexCode encUnary)
    (source : ∀ j, addr j + answer j ≤ src j) (target : ∀ j, src j + addr j ≤ dst j)
    (ctrl : ∀ j, dst j + answer j ≤ flag j) (fits : ∀ j, flag j < width j) :
    SlotLayout width addr answer where
  before := before
  after := after
  active j := lookupSlot (addr j) (answer j) (src j) (dst j) (flag j)
  activeTime := lookupSlot_polytime aTime bTime sTime dTime fTime
  activeValid j := lookupSlot_wellFormed (source j) (target j) (ctrl j) (fits j)

end EchoOT.HonestSimulation.Decision
