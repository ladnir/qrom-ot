module

public import EchoOT.HonestSimulationDecisionRounds
import all EchoOT.NativeReplayFlatten
import all EchoOT.HonestSimulationDecisionHistory

/-!
# Consecutive native stages with different private alphabets

The trusted prelude records typed oracle replies. The controller stages
record commands instead. Their native storage windows are separate, while
both stages act on the same coherent physical state.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Deferred

open Cslib.Quantum NativeReplayFlatten Finset
open scoped BigOperators

variable {Y X K : Type} [Fintype Y] [Fintype X] [Fintype K]
variable (stage : ℕ → Space Y →ₗᵢ[ℂ] Space Y)

theorem run_add (v : Space Y) (start later : ℕ) :
    run stage v (start + later) =
      run (fun j => stage (start+j)) (run stage v start) later := by
  induction later with
  | zero => rfl
  | succ later ih =>
    change stage (start+later) (run stage v (start+later)) =
      stage (start+later) (run (fun j => stage (start+j)) (run stage v start) later)
    rw [ih]

theorem run_sum (u : K → Space Y) (n : ℕ) :
    run stage (∑ k, u k) n = ∑ k, run stage (u k) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, map_sum]

variable (readX : ℕ → Y → X) (capX : ℕ)
variable (readK : ℕ → Y → K) (capK : ℕ)

abbrev Later := fun j => stage (capX + j)

@[expose] noncomputable def inBranch (v : Space Y) (h : History X capX × History K capK) : Space Y :=
  branch readK (Later stage capX) (branch readX stage v capX h.1) capK h.2

theorem two_phase_total (v : Space Y) :
    run stage v (capX + capK) = ∑ h, inBranch stage readX capX readK capK v h := by
  classical
  rw [run_add stage, ← sum_branch readX stage v capX, run_sum]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun h _ => (sum_branch readK (Later stage capX) _ capK).symm)

variable (hold : ∀ j (h : History X capX) (v : Space Y),
  Supported readX h v → Supported readX h (stage (capX + j) v))

include hold

omit [Fintype X] [Fintype K] in
/-- The later slots may write their own records and read the prelude's
records. The older records retain the same values. -/
theorem later_protects (h : History X capX) (v : Space Y) (start : Supported readX h v)
    (j : ℕ) (o : History K j) :
    Supported readX h (branch readK (Later stage capX) v j o) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    obtain ⟨o,x⟩ := o
    classical
    intro y wrong
    rw [branch, projOutcomes_apply, hold j h _ (ih o) y wrong]
    simp

omit [Fintype X] [Fintype K] in
theorem two_phase_support (first : Keeps readX stage) (second : Keeps readK (Later stage capX))
    (v : Space Y) (h : History X capX × History K capK) (y : Y)
    (differs : (history readX capX y, history readK capK y) ≠ h) :
    (inBranch stage readX capX readK capK v h).ofLp y = 0 := by
  rcases h with ⟨p,s⟩
  by_cases hp : history readX capX y = p
  · exact supported_branch readK (Later stage capX) second _ capK s y
      (fun hs => differs (Prod.ext hp hs))
  · exact later_protects stage readX capX readK hold p _
      (supported_branch readX stage first v capX p) capK s y hp

/-- Ordinary coherent execution sums the live residual masses of both
consecutive adaptive stages. The continuation sees its actual earlier history. -/
theorem two_phase_readout (first : Keeps readX stage) (second : Keeps readK (Later stage capX))
    (v : Space Y) (accept : History X capX × History K capK → Bool) :
    measureProb (run stage v (capX + capK))
      (univ.filter (fun y => accept (history readX capX y, history readK capK y))) =
      ∑ h, if accept h then ‖inBranch stage readX capX readK capK v h‖ ^ 2 else 0 := by
  classical
  rw [two_phase_total stage readX capX readK capK v]
  exact measure_trace accept _ (two_phase_support stage readX capX readK capK hold first second v)


omit hold

section Ordinary

open LocalUC SenderLWE Turing.MultiTapeTM
variable {O : Oracle} {security : ℕ}
variable (prep : NativeTest O security) (word : Word) (H : O.Table security)
variable (count : OracleInputSize → ℕ) (codes : OracleInputSize → ℕ → OracleCircuit)
variable (countTime : ComputableInPolyTime count encOracleInputSize encUnary)
variable (codesTime : ComputableInPolyTime (fun x : OracleInputSize × ℕ => codes x.1 x.2)
  (encPair encOracleInputSize encUnary) (encList encOracleGateCode))
variable (valid : ∀ n l j, j < count ⟨n,l⟩ → ∀ g ∈ codes ⟨n,l⟩ j,
  g.WellFormed (prep.circuit.description n l).queryWidth
    (prep.circuit.description n l).responseWidth (prep.circuit.description n l).width)

local notation "T" => withSlotsTest prep count codes countTime codesTime valid
local notation "D" => prep.circuit.description security word.length
local notation "C" => EchoOT.HonestSimulation.Decision.Deferred.stage prep word H codes
local notation "u" => init prep word H

theorem native_two_phase_readout (emits : 0 < (D).outputWidth)
    (before after : ℕ) (layout : count ⟨security,word.length⟩ = before + after)
    (emitFirst : ℕ → Label prep word → X) (emitSecond : ℕ → Label prep word → K)
    (keepFirst : Keeps emitFirst C) (keepSecond : Keeps emitSecond (Later C before))
    (keepEarlier : ∀ j (h : History X before) (v : Space (Label prep word)),
      Supported emitFirst h v → Supported emitFirst h (C (before+j) v))
    (accept : History X before × History K after → Bool)
    (wired : ∀ y : Label prep word, (run C u (before+after)).ofLp y ≠ 0 →
      y ⟨0, emits.trans_le (prep.circuit.wellFormed security word.length).output_le⟩ =
        accept (history emitFirst before y, history emitSecond after y)) :
    ((T).output word H true).toReal =
      ∑ h, if accept h then ‖inBranch C emitFirst before emitSecond after u h‖ ^ 2 else 0 := by
  classical
  have head := output_head T word H emits
  dsimp only at head
  rw [head]
  rw [withSlots_run prep.circuit count codes countTime codesTime valid]
  change measureProb ((List.range (count ⟨security,word.length⟩)).foldl
    (fun v j => C j v) u) _ = _
  rw [layout, ← run_fold, measure_support _ _ _ wired]
  exact two_phase_readout C emitFirst before emitSecond after keepEarlier keepFirst keepSecond u accept

end Ordinary

end EchoOT.HonestSimulation.Decision.Deferred
