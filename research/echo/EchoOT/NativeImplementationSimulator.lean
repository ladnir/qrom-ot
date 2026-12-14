module

public import EchoOT.NativeImplementationCompose
public import EchoOT.NativeImplementationWireCopy

/-!
# A native controller with classical simulator routines

The ordinary word programs compile to native reversible gates. Wiring stages
use CNOT and Toffoli, including guarded moves. The native port read computes and erases the
shared response accumulator and is charged along with the wrapped batch.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM

/-- Ordinary uniform program on the bounded classical word exposed to a
stage. The input and output lengths specify its fixed wire windows. -/
structure WordRoutine where
  inputs : OracleInputSize → ℕ
  outputs : OracleInputSize → ℕ
  run : OracleInputSize × Word → Word
  inputsTime : ComputableInPolyTime inputs encOracleInputSize encUnary
  outputsTime : ComputableInPolyTime outputs encOracleInputSize encUnary
  runTime : ComputableInPolyTime run (encPair encOracleInputSize encBits) encBits

abbrev WordRoutine.Block (R : WordRoutine) :=
  ClassicalBlock encOracleInputSize R.inputs R.outputs R.run

noncomputable def WordRoutine.compile (R : WordRoutine) : R.Block :=
  Classical.choice (classicalBlock_exists R.inputsTime R.outputsTime R.runTime)

structure WireRouting (width : OracleInputSize → ℕ) where
  gates : OracleInputSize → List GateCode
  polytime : ComputableInPolyTime gates encOracleInputSize (encList encGateCode)
  classical : ∀ s, GateCode.IsClassical (width s) (gates s)
  controlledXor : ∀ s g, g ∈ gates s → 0 < g.2.2.length

/-- Concrete allocation of physical registers for the two ordinary
programs, native batch, and private controller suffix. -/
structure SimulatorLayout {O : Oracle} (A : Controller O) (cap : ℕ → ℕ)
    (prep post : WordRoutine) (P : prep.Block) (Q : post.Block) where
  width : OracleInputSize → ℕ
  output : OracleInputSize → ℕ
  workspace : ℕ → ℕ
  preStart : OracleInputSize → ℕ
  postStart : OracleInputSize → ℕ
  coinStart : OracleInputSize → ℕ
  coinCount : ℕ → ℕ
  widthTime : ComputableInPolyTime width encOracleInputSize encUnary
  outputTime : ComputableInPolyTime output encOracleInputSize encUnary
  workspaceTime : ComputableInPolyTime workspace encUnary encUnary
  preStartTime : ComputableInPolyTime preStart encOracleInputSize encUnary
  postStartTime : ComputableInPolyTime postStart encOracleInputSize encUnary
  coinStartTime : ComputableInPolyTime coinStart encOracleInputSize encUnary
  coinCountTime : ComputableInPolyTime coinCount encUnary encUnary
  inputFits : ∀ s, 2 * s.securityParameter + 1 + s.classicalInputLength +
    workspace s.securityParameter ≤ width s
  outputFits : ∀ s, output s + workspace s.securityParameter = width s
  room : ∀ n, A.workspace n ≤ workspace n
  coinFresh : ∀ s, 2 * s.securityParameter + 1 + s.classicalInputLength +
    workspace s.securityParameter ≤ coinStart s
  coinFits : ∀ s, coinStart s + coinCount s.securityParameter ≤ width s
  prepFits : ∀ s, preStart s + (P.width s + prep.outputs s) ≤ width s
  postFits : ∀ s, postStart s + (Q.width s + post.outputs s) ≤ width s
  activationFits : ∀ s, activationWidth A cap s.securityParameter ≤ width s
  enter : WireRouting width
  enable : WireRouting width
  readLayout : OracleInputSize → ProgramLayout
  readLayoutTime : ComputableInPolyTime readLayout encOracleInputSize encProgramLayout
  readAddress : ∀ s, (readLayout s).address = O.addressWidth s.securityParameter
  readResponse : ∀ s, (readLayout s).response = O.answerWidth s.securityParameter
  readValid : ∀ s, (readLayout s).Valid ((readLayout s).address+(readLayout s).response) 1 (width s)
  capture : WireRouting width
  leave : WireRouting width

private theorem shiftBlock_polytime {base : OracleInputSize → ℕ}
    (baseTime : ComputableInPolyTime base encOracleInputSize encUnary)
    {gs : OracleInputSize → List GateCode}
    (gatesTime : ComputableInPolyTime gs encOracleInputSize (encList encGateCode)) :
    ComputableInPolyTime (fun s => (gs s).map (GateCode.shift (base s)))
      encOracleInputSize (encList encGateCode) := by
  let n := encPair encOracleInputSize encGateCode
  have s := ComputableInPolyTime.fst encOracleInputSize encGateCode
  have g := ComputableInPolyTime.snd encOracleInputSize encGateCode
  have moved := shiftPhase_polytime (baseTime.comp s)
    ((ComputableInPolyTime.const false).prod g : ComputableInPolyTime
      (fun p : OracleInputSize × GateCode => (false,p.2)) n encPhaseGateCode)
  exact (ComputableTidilyInPolyTime.mapWithInput gatesTime.tidy
    (f := fun s g => GateCode.shift (base s) g) moved.snd'.tidy).computableInPolyTime

private theorem shiftBlock_classical {w W base : ℕ} (fit : base + w ≤ W)
    {gs : List GateCode} (h : GateCode.IsClassical w gs) :
    GateCode.IsClassical W (gs.map (GateCode.shift base)) := by
  intro g hg
  obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp hg
  exact ⟨(h orig mem).1, (h orig mem).2.shift fit⟩

section Family
variable {O : Oracle} {A : Controller O} {cap : ℕ → ℕ}
  {prep post : WordRoutine} {P : prep.Block} {Q : post.Block}
  (L : SimulatorLayout A cap prep post P Q)

@[expose] def SimulatorLayout.coinCodes (s : OracleInputSize) : List GateCode :=
  (List.range (L.coinCount s.securityParameter)).map fun j => (true,L.coinStart s+j,[])

theorem SimulatorLayout.coinCodes_polytime :
    ComputableInPolyTime L.coinCodes encOracleInputSize (encList encGateCode) := by
  have size := encOracleInputSize_securityParameter_polyTime ComputableInPolyTime.id'
  have ranges := ComputableTidilyInPolyTime.range.comp (L.coinCountTime.comp size).tidy
  have s := ComputableInPolyTime.fst encOracleInputSize encUnary
  have j := ComputableInPolyTime.snd encOracleInputSize encUnary
  have one : ComputableInPolyTime
      (fun p : OracleInputSize × ℕ => ((true,L.coinStart p.1 + p.2,[]) : GateCode))
      (encPair encOracleInputSize encUnary) encGateCode :=
    (ComputableInPolyTime.const true).prod
      ((ComputableInPolyTime.unary_add' (L.coinStartTime.comp s) j).prod
        (ComputableInPolyTime.const []))
  exact (ComputableTidilyInPolyTime.mapWithInput ranges one.tidy).computableInPolyTime

theorem SimulatorLayout.coinCodes_wellFormed (s : OracleInputSize) {a b : ℕ} :
    ∀ g ∈ classicalInstructions (L.coinCodes s), g.WellFormed a b (L.width s) := by
  intro g mem
  obtain ⟨code,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨(Nat.add_lt_add_left (List.mem_range.mp hj) _).trans_le (L.coinFits s), rfl⟩

@[expose] def SimulatorLayout.prepare (s : OracleInputSize) : List GateCode :=
  L.enter.gates s ++ (P.contiguous s).map (GateCode.shift (L.preStart s)) ++ L.enable.gates s

@[expose] def SimulatorLayout.finish (s : OracleInputSize) : List GateCode :=
  L.capture.gates s ++ (Q.contiguous s).map (GateCode.shift (L.postStart s)) ++ L.leave.gates s

theorem SimulatorLayout.prepare_polytime :
    ComputableInPolyTime L.prepare encOracleInputSize (encList encGateCode) :=
  ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' L.enter.polytime
      (shiftBlock_polytime L.preStartTime P.contiguous_polytime)) L.enable.polytime

theorem SimulatorLayout.finish_polytime :
    ComputableInPolyTime L.finish encOracleInputSize (encList encGateCode) :=
  ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' L.capture.polytime
      (shiftBlock_polytime L.postStartTime Q.contiguous_polytime)) L.leave.polytime

theorem SimulatorLayout.prepare_classical (s : OracleInputSize) :
    GateCode.IsClassical (L.width s) (L.prepare s) := by
  intro g mem
  simp only [SimulatorLayout.prepare, List.mem_append] at mem
  rcases mem with (enter | program) | enable
  · exact L.enter.classical s g enter
  · exact shiftBlock_classical (L.prepFits s) (P.contiguous_classical s) g program
  · exact L.enable.classical s g enable

theorem SimulatorLayout.finish_classical (s : OracleInputSize) :
    GateCode.IsClassical (L.width s) (L.finish s) := by
  intro g mem
  simp only [SimulatorLayout.finish, List.mem_append] at mem
  rcases mem with (capture | program) | leave
  · exact L.capture.classical s g capture
  · exact shiftBlock_classical (L.postFits s) (Q.contiguous_classical s) g program
  · exact L.leave.classical s g leave

@[expose] def SimulatorLayout.portRead (s : OracleInputSize) : OracleCircuit :=
  guardProgram (L.readLayout s) [.query]

theorem SimulatorLayout.portRead_polytime :
    ComputableInPolyTime L.portRead encOracleInputSize (encList encOracleGateCode) :=
  guardProgram_polytime L.readLayoutTime (ComputableInPolyTime.const _)

theorem SimulatorLayout.portRead_eq (s : OracleInputSize) :
    L.portRead s = guardedOracle (L.readLayout s) := by
  simp [SimulatorLayout.portRead, guardProgram, guardedInstruction]

@[simp] theorem SimulatorLayout.portRead_queries (s : OracleInputSize) :
    (L.portRead s).queryCount = 2 := by
  rw [L.portRead_eq, guardedOracle_queries]

theorem SimulatorLayout.portRead_wellFormed (s : OracleInputSize) :
    ∀ g ∈ L.portRead s, g.WellFormed (O.addressWidth s.securityParameter)
      (O.answerWidth s.securityParameter) (L.width s) := by
  rw [L.portRead_eq, ← L.readAddress s, ← L.readResponse s]
  exact guardedOracle_wellFormed (L.readValid s)

theorem SimulatorLayout.portRead_basis (s : OracleInputSize)
    (H : (Fin (L.readLayout s).address → Bool) → Fin (L.readLayout s).response → Bool)
    (z : Fin (L.width s) → Bool)
    (clean : ∀ j : Fin (L.width s), j.val < (L.readLayout s).address → z j = false) :
    let P := L.readLayout s
    let target := P.offset + P.address
    (OracleCircuit.toCircuit (L.width s) H (L.portRead s)).eval (ket z) =
      ket (fun j => z j ^^ if onTarget : target ≤ j.val ∧ j.val < target + P.response then
        z ⟨P.selector, (L.readValid s).selector_lt⟩ &&
          H (fun i : Fin P.address => z ⟨P.offset+i.val, (L.readValid s).logicalAddress_lt i⟩)
            ⟨j.val-target, by change j.val-target < P.response; omega⟩ else false) := by
  dsimp only
  rw [L.portRead_eq]
  exact guardedOracle_eval_ket (L.readValid s) H z clean

private theorem batch_oracleFits (n : ℕ) :
    (batchRegisters A n).1 + (batchRegisters A n).2 ≤ batchWidth A cap n := by
  simp only [batchWidth, batchLayout, batchRegisters]
  omega

abbrev SimulatorLayout.preparationFamily : UniformOracleCircuitFamily where
  description n l :=
    let s : OracleInputSize := ⟨n,l⟩
    ⟨L.width s, (batchRegisters A n).1, (batchRegisters A n).2, L.workspace n,
      L.output s, classicalInstructions (L.coinCodes s ++ L.prepare s) ++ L.portRead s⟩
  computableInPolyTime_description := by
    have n := encOracleInputSize_securityParameter_polyTime ComputableInPolyTime.id'
    have widths := (batchRegisters_polytime A).comp n
    exact encOracleCircuitDescription_mk_polyTime L.widthTime widths.fst' widths.snd'
      (L.workspaceTime.comp n) L.outputTime (ComputableInPolyTime.listAppend'
        (classicalInstructions_polytime.comp (ComputableInPolyTime.listAppend'
          L.coinCodes_polytime L.prepare_polytime)) L.portRead_polytime)
  wellFormed n l := by
    let s : OracleInputSize := ⟨n,l⟩
    have a := L.activationFits s
    have b := batch_oracleFits (A := A) (cap := cap) n
    have c : batchWidth A cap n ≤ L.width s := by
      change activationWidth A cap n ≤ L.width s at a
      unfold activationWidth activationCommand at a
      omega
    refine ⟨L.inputFits s, b.trans c, (Nat.le_add_right ..).trans (L.outputFits s).le, ?_⟩
    intro g mem
    rcases List.mem_append.mp mem with before | read
    · obtain ⟨code,h,rfl⟩ := List.mem_map.mp before
      rcases List.mem_append.mp h with coin | pre
      · exact L.coinCodes_wellFormed s _ (List.mem_map_of_mem coin)
      · exact (L.prepare_classical s code pre).2
    · have inner := L.portRead_wellFormed s g read
      change g.WellFormed (O.addressWidth n) (O.answerWidth n) (L.width s) at inner
      rw [← A.query_width n 0, ← A.answer_width n 0] at inner
      exact inner

/-- The simulator is a concrete native controller on the original local
session oracle and port syntax. Both ordinary programs use the actual TM
compiler, and all gates and queries contribute to the ordinary budget. -/
abbrev SimulatorLayout.controller
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) : Controller O where
  circuit :=
    withTerminal
      (withActivation A L.preparationFamily cap capTime bounded
        (fun n l => L.activationFits ⟨n,l⟩) (fun n _ => A.query_width n 0)
        (fun n _ => A.answer_width n 0))
      L.finish L.output L.finish_polytime L.outputTime
      (fun n l => L.finish_classical ⟨n,l⟩)
      (fun n l => (Nat.le_add_right ..).trans (L.outputFits ⟨n,l⟩).le)
  workspace := L.workspace
  receive := receive
  activations := ticks
  input_width := fun _ _ => rfl
  output_width := fun n l => L.outputFits ⟨n,l⟩
  query_width := fun n _ => A.query_width n 0
  answer_width := fun n _ => A.answer_width n 0

theorem SimulatorLayout.controller_queryCharge
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) (n l : ℕ) :
    ((L.controller capTime bounded receive ticks).circuit.description n l).instructions.queryCount =
      2 + 2 * ((List.range (candidateCount A n)).map
        (fun i => (A.circuit.description n i).instructions.queryCount)).sum := by
  change (((classicalInstructions (L.coinCodes ⟨n,l⟩ ++ L.prepare ⟨n,l⟩) ++ L.portRead ⟨n,l⟩) ++
    activationProgram A cap n) ++ classicalInstructions (L.finish ⟨n,l⟩)).queryCount = _
  simp only [OracleCircuit.queryCount_append, classicalInstructions_queries, L.portRead_queries,
    activationProgram_queryCharge, Nat.zero_add, Nat.add_zero]

theorem SimulatorLayout.controller_run
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) (n : ℕ) (word : Word)
    (H : (Fin (batchRegisters A n).1 → Bool) → Fin (batchRegisters A n).2 → Bool)
    (ψ : Qubits (L.workspace n)) :
    let S := L.controller capTime bounded receive ticks
    let s : OracleInputSize := ⟨n,word.length⟩
    let w := L.width s
    let F := L.preparationFamily
    S.circuit.run n word H ψ =
      (Circuit.ofCodes w (L.finish s)).eval
        ((OracleCircuit.toCircuit w H (activationProgram A cap n)).eval
          ((OracleCircuit.toCircuit w H (L.portRead s)).eval
            ((Circuit.ofCodes w (L.coinCodes s ++ L.prepare s)).eval (F.initialState n word ψ)))) := by
  dsimp only
  let S := L.controller capTime bounded receive ticks
  let F := L.preparationFamily
  have init : S.circuit.initialState n word ψ = F.initialState n word ψ := by
    rw [S.circuit.initialState_apply, F.initialState_apply]
  rw [S.circuit.run_apply, init]
  change (OracleCircuit.toCircuit _ H (((classicalInstructions
    (L.coinCodes ⟨n,word.length⟩ ++ L.prepare ⟨n,word.length⟩) ++
    L.portRead ⟨n,word.length⟩) ++ activationProgram A cap n) ++
      classicalInstructions (L.finish ⟨n,word.length⟩))).eval _ = _
  simp only [OracleCircuit.toCircuit_append, Circuit.eval_append, classicalInstructions_semantics]
  rfl

end Family

/-- Entry point using the compiled versions of both ordinary programs. The
layout specifies wire placement for the widths returned by the pinned
deterministic compiler. -/
noncomputable def compiledController {O : Oracle} (A : Controller O) (cap : ℕ → ℕ)
    (prep post : WordRoutine)
    (L : SimulatorLayout A cap prep post prep.compile post.compile)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) : Controller O :=
  L.controller capTime bounded receive ticks

theorem compiledController_room {O : Oracle} (A : Controller O) (cap : ℕ → ℕ)
    (prep post : WordRoutine)
    (L : SimulatorLayout A cap prep post prep.compile post.compile)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) :
    ∀ n, A.workspace n ≤ (compiledController A cap prep post L capTime bounded receive ticks).workspace n :=
  L.room

/-- Choose receive and clock bounds from the wrapped adversary and the
private protocol costs alone. The resulting native controller has one
polynomial bound for every sequence of actual capped activations. -/
theorem compiledController_with_budgets {O : Oracle} (A : Controller O) (cap : ℕ → ℕ)
    (prep post : WordRoutine)
    (L : SimulatorLayout A cap prep post prep.compile post.compile)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (replies setup perCall : ℕ → ℕ)
    (replyPoly : Cslib.PolynomiallyBounded replies)
    (setupPoly : Cslib.PolynomiallyBounded setup)
    (callPoly : Cslib.PolynomiallyBounded perCall) :
    ∃ receive ticks,
      (∀ n, A.receive.eval n ≤ receive.eval n ∧ replies n ≤ receive.eval n ∧ 4 ≤ receive.eval n) ∧
      (∀ n, setup n + A.activations.eval n * perCall n + 1 ≤ ticks.eval n) ∧
      let S := compiledController A cap prep post L capTime bounded receive ticks
      (∀ n, A.workspace n ≤ S.workspace n) ∧ ∃ B : ℕ → ℕ,
        Cslib.PolynomiallyBounded B ∧ ∀ n (words : List Word),
        words.length ≤ S.activations.eval n →
        (words.map (fun w => let D := S.circuit.description n (S.read n w).length
          D.width + D.instructions.length)).sum ≤ B n := by
  obtain ⟨receive, recv⟩ := exists_wrapper_receive A (fun n => replies n + 4)
    (replyPoly.add (Cslib.PolynomiallyBounded.const 4))
  obtain ⟨ticks, stops⟩ := exists_wrapper_budget setup perCall A.activations setupPoly callPoly
  let S := compiledController A cap prep post L capTime bounded receive ticks
  exact ⟨receive, ticks, fun n => ⟨(recv n).1, (Nat.le_add_right ..).trans (recv n).2,
    (Nat.le_add_left ..).trans (recv n).2⟩, stops, L.room, S.exists_history_bound⟩

end EchoOT.NativeImplementation
