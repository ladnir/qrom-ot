module

public import EchoOT.HonestSimulationDecisionSampling
public import EchoOT.NativeImplementationCircuit

/-!
# Native circuit slots for the staged honest decision observer

Each native slot has the same physical register and oracle ports. The
generator enumerates time indices only. Classical histories remain in wires,
so even a slot that routes on private coherent data is generated just once.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC SenderLWE Cslib.Quantum Turing.MultiTapeTM

@[expose] def slotCodes (count : ℕ) (step : ℕ → OracleCircuit) : OracleCircuit :=
  (List.range count).flatMap step

theorem slotCodes_polytime {count : OracleInputSize → ℕ}
    {step : OracleInputSize → ℕ → OracleCircuit}
    (countTime : ComputableInPolyTime count encOracleInputSize encUnary)
    (stepTime : ComputableInPolyTime (fun x : OracleInputSize × ℕ => step x.1 x.2)
      (encPair encOracleInputSize encUnary) (encList encOracleGateCode)) :
    ComputableInPolyTime (fun x => slotCodes (count x) (step x))
      encOracleInputSize (encList encOracleGateCode) :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp countTime) stepTime

theorem slotCodes_wellFormed {count addr response width : ℕ} (step : ℕ → OracleCircuit)
    (valid : ∀ j < count, ∀ g ∈ step j, g.WellFormed addr response width) :
    ∀ g ∈ slotCodes count step, g.WellFormed addr response width := by
  intro g hg
  obtain ⟨j,hj,hg⟩ := List.mem_flatMap.mp hg
  exact valid j (List.mem_range.mp hj) g hg

theorem slotCodes_run {addr response width : ℕ}
    (H : (Fin addr → Bool) → Fin response → Bool) (step : ℕ → OracleCircuit)
    (count : ℕ) (v : Qubits width) :
    Circuit.eval (OracleCircuit.toCircuit width H (slotCodes count step)) v =
      (List.range count).foldl
        (fun ψ j => Circuit.eval (OracleCircuit.toCircuit width H (step j)) ψ) v := by
  induction count with
  | zero => simp [slotCodes, OracleCircuit.toCircuit, Circuit.eval_nil]
  | succ count ih =>
    unfold slotCodes at *
    rw [List.range_succ, List.foldl_append, List.flatMap_append]
    simp only [List.flatMap_singleton, List.foldl_cons, List.foldl_nil,
      OracleCircuit.toCircuit_append, Circuit.eval_append, ih]

/-- The resource accounting treats a physical oracle query as one query.
Each selected slot pays its syntactic cost once. -/
theorem slotCodes_within {width count : ℕ} (step : ℕ → OracleCircuit)
    (budget : OracleCircuit.Resources)
    (room : width ≤ budget.qubits)
    (fits : ∀ j < count, (step j).Within width budget) :
    (slotCodes count step).Within width
      ⟨budget.qubits, count * budget.gates, count * budget.queries⟩ := by
  refine ⟨room, ?_, ?_⟩
  · induction count with
    | zero => simp [slotCodes, OracleCircuit.gateCount]
    | succ count ih =>
      have sub := ih fun j h => fits j (h.trans (Nat.lt_succ_self count))
      simp only [slotCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        OracleCircuit.gateCount_append, Nat.succ_mul]
      exact add_le_add sub (fits count (Nat.lt_succ_self count)).2.1
  · induction count with
    | zero => simp [slotCodes, OracleCircuit.queryCount]
    | succ count ih =>
      have sub := ih fun j h => fits j (h.trans (Nat.lt_succ_self count))
      simp only [slotCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        OracleCircuit.queryCount_append, Nat.succ_mul]
      exact add_le_add sub (fits count (Nat.lt_succ_self count)).2.2

variable (F : UniformOracleCircuitFamily) (count : OracleInputSize → ℕ)
variable (step : OracleInputSize → ℕ → OracleCircuit)
variable (countTime : ComputableInPolyTime count encOracleInputSize encUnary)
variable (stepTime : ComputableInPolyTime (fun x : OracleInputSize × ℕ => step x.1 x.2)
      (encPair encOracleInputSize encUnary) (encList encOracleGateCode))
variable (valid : ∀ n l j, j < count ⟨n,l⟩ → ∀ g ∈ step ⟨n,l⟩ j,
  g.WellFormed (F.description n l).queryWidth (F.description n l).responseWidth
    (F.description n l).width)

/-- Append every time-indexed slot to a native preparation circuit. Slots
share one physical register and may reuse it or reserve disjoint registers
for new histories. -/
abbrev withSlots : UniformOracleCircuitFamily where
  description n l :=
    let D := F.description n l
    { D with instructions := D.instructions ++ slotCodes (count ⟨n,l⟩) (step ⟨n,l⟩) }
  computableInPolyTime_description := by
    have old := F.computableInPolyTime_description
    exact encOracleCircuitDescription_mk_polyTime
      (encOracleCircuitDescription_width_polyTime old)
      (encOracleCircuitDescription_queryWidth_polyTime old)
      (encOracleCircuitDescription_responseWidth_polyTime old)
      (encOracleCircuitDescription_quantumInputWidth_polyTime old)
      (encOracleCircuitDescription_outputWidth_polyTime old)
      (ComputableInPolyTime.listAppend' (encOracleCircuitDescription_instructions_polyTime old)
        (slotCodes_polytime countTime stepTime))
  wellFormed n l := by
    have old := F.wellFormed n l
    refine ⟨old.input_le, old.query_le, old.output_le, ?_⟩
    intro g hg
    rcases List.mem_append.mp hg with pre | post
    · exact old.instructions g pre
    · exact slotCodes_wellFormed (step ⟨n,l⟩) (valid n l) g post

theorem withSlots_run (n : ℕ) (x : Word)
    (H : (Fin (F.description n x.length).queryWidth → Bool) →
      Fin (F.description n x.length).responseWidth → Bool)
    (ψ : Qubits (F.description n x.length).quantumInputWidth) :
    (withSlots F count step countTime stepTime valid).run n x H ψ =
      (List.range (count ⟨n,x.length⟩)).foldl
        (fun v j => Circuit.eval (OracleCircuit.toCircuit (F.description n x.length).width
          H (step ⟨n,x.length⟩ j)) v) (F.run n x H ψ) := by
  let G := withSlots F count step countTime stepTime valid
  have initial : G.initialState n x ψ = F.initialState n x ψ := by
    rw [G.initialState_apply n x ψ, F.initialState_apply n x ψ]
  rw [G.run_apply n x H ψ, initial, F.run_apply n x H ψ]
  change (OracleCircuit.toCircuit _ H
    ((F.description n x.length).instructions ++
      slotCodes (count ⟨n,x.length⟩) (step ⟨n,x.length⟩))).eval _ = _
  rw [OracleCircuit.toCircuit_append, Circuit.eval_append, slotCodes_run]


/-- Charge the initial sampler and every later slot to the actual final
native instruction list. Width is shared and gate and query costs add. -/
theorem withSlots_within (n l : ℕ) (pre slot : OracleCircuit.Resources)
    (initial : (F.description n l).instructions.Within (F.description n l).width pre)
    (each : ∀ j < count ⟨n,l⟩, (step ⟨n,l⟩ j).Within (F.description n l).width slot) :
    let D := (withSlots F count step countTime stepTime valid).description n l
    D.instructions.Within D.width
      ⟨pre.qubits, pre.gates + count ⟨n,l⟩ * slot.gates,
        pre.queries + count ⟨n,l⟩ * slot.queries⟩ := by
  let caps := {slot with qubits := pre.qubits}
  have rest := slotCodes_within (step ⟨n,l⟩) caps initial.1
    (fun j hj => ⟨initial.1, (each j hj).2⟩)
  refine ⟨initial.1, ?_, ?_⟩
  · exact (OracleCircuit.gateCount_append _ _).le.trans
      (add_le_add initial.2.1 rest.2.1)
  · exact (OracleCircuit.queryCount_append _ _).le.trans
      (add_le_add initial.2.2 rest.2.2)



/-- A native test retains its advice and read-only oracle across every slot.
The first output wire keeps the ordinary decision-test interpretation. -/
abbrev withSlotsTest {O : Oracle} {n : ℕ} (prep : NativeTest O n)
    (count : OracleInputSize → ℕ) (step : OracleInputSize → ℕ → OracleCircuit)
    (countTime : ComputableInPolyTime count encOracleInputSize encUnary)
    (stepTime : ComputableInPolyTime (fun x : OracleInputSize × ℕ => step x.1 x.2)
        (encPair encOracleInputSize encUnary) (encList encOracleGateCode))
    (valid : ∀ n l j, j < count ⟨n,l⟩ → ∀ g ∈ step ⟨n,l⟩ j,
      g.WellFormed (prep.circuit.description n l).queryWidth
        (prep.circuit.description n l).responseWidth (prep.circuit.description n l).width) :
    NativeTest O n where
  circuit := withSlots prep.circuit count step countTime stepTime valid
  adviceWidth := prep.adviceWidth
  advice := prep.advice
  normalized := prep.normalized
  inputWidth := prep.inputWidth
  queryWidth := prep.queryWidth
  responseWidth := prep.responseWidth

end EchoOT.HonestSimulation.Decision
