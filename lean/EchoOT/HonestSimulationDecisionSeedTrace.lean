module

public import EchoOT.HonestSimulationDecisionPackedTrace
import all EchoOT.NativeReplayFlatten
import all EchoOT.HonestSimulationDecisionHistory

/-!
# Private sampler and the retained native histories

The preparation circuit is run once at the supplied challenge. Its
persistent seed register is partitioned without observing it. The following
real native slots preserve both this seed and all already produced records.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Deferred

open Cslib.Quantum NativeReplayFlatten Finset
open scoped BigOperators

variable {Y S X K : Type} [Fintype Y] [Fintype S] [Fintype X] [Fintype K]
variable (seed : Y → S) (u : Space Y)

@[expose] noncomputable def seedState (s : S) : Space Y := by
  classical
  exact projOutcomes (fun y => seed y = s) u

theorem sum_seedState : ∑ s, seedState seed u s = u := by
  classical
  ext y
  simp only [WithLp.ofLp_sum, Finset.sum_apply, seedState, projOutcomes_apply]
  rw [sum_eq_single (seed y)]
  · simp
  · intro s _ different
    simp [Ne.symm different]
  · simp

variable (C : ℕ → Space Y →ₗᵢ[ℂ] Space Y)
variable (emitFirst : ℕ → Y → X) (before : ℕ)
variable (emitSecond : ℕ → Y → K) (after : ℕ)

@[expose] def SeedSupport (s : S) (v : Space Y) : Prop :=
  ∀ y, seed y ≠ s → v.ofLp y = 0

variable (keepSeed : ∀ j s v, SeedSupport seed s v → SeedSupport seed s (C j v))

omit [Fintype S] [Fintype X] [Fintype K] in
private theorem branch_seed_preserve {T : Type} (emit : ℕ → Y → T)
    (stage : ℕ → Space Y →ₗᵢ[ℂ] Space Y)
    (protects : ∀ j s v, SeedSupport seed s v → SeedSupport seed s (stage j v))
    {s : S} {v : Space Y} (supported : SeedSupport seed s v)
    (cap : ℕ) (h : History T cap) :
    SeedSupport seed s (branch emit stage v cap h) := by
  induction cap with
  | zero => exact supported
  | succ j ih =>
    obtain ⟨h,t⟩ := h
    classical
    intro y off
    rw [branch, projOutcomes_apply, protects j s _ (ih h) y off]
    simp

abbrev SeedHistory := S × (History X before × History K after)

@[expose] noncomputable def seededBranch (label : SeedHistory (S := S) (X := X) (K := K) before after) :
    Space Y :=
  inBranch C emitFirst before emitSecond after (seedState seed u label.1) label.2

theorem seededTotal :
    run C u (before+after) =
      ∑ h, seededBranch seed u C emitFirst before emitSecond after h := by
  classical
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [← sum_seedState seed u, run_sum C]
  apply sum_congr rfl
  intro s _
  exact two_phase_total C emitFirst before emitSecond after (seedState seed u s)

def seededHistory (y : Y) : SeedHistory (S := S) (X := X) (K := K) before after :=
  (seed y, history emitFirst before y, history emitSecond after y)

include keepSeed in
omit [Fintype S] [Fintype X] [Fintype K] in
theorem seededSupport (keepFirst : Keeps emitFirst C) (keepSecond : Keeps emitSecond (Later C before))
    (keepEarlier : ∀ j (h : History X before) v, Supported emitFirst h v → Supported emitFirst h (C (before+j) v))
    (l : SeedHistory (S := S) (X := X) (K := K) before after) (y : Y)
    (off : seededHistory seed emitFirst before emitSecond after y ≠ l) :
    (seededBranch seed u C emitFirst before emitSecond after l).ofLp y = 0 := by
  rcases l with ⟨s,h⟩
  by_cases actual : seed y = s
  · apply two_phase_support C emitFirst before emitSecond after keepEarlier keepFirst keepSecond
    exact fun same => off (Prod.ext actual same)
  · have start : SeedSupport seed s (seedState seed u s) := by
      classical
      intro z diff
      rw [seedState, projOutcomes_apply, ite_eq_right diff]
    have first := branch_seed_preserve seed emitFirst C keepSeed start before h.1
    have second := branch_seed_preserve seed emitSecond (Later C before)
      (fun j => keepSeed (before+j)) first after h.2
    exact second y actual

include keepSeed in
/-- Readout of one ordinary run is the direct sum over the private tape
register and both adaptive histories. Neither logical phase sees the
outside samplers' data except through its permitted input wires. -/
theorem seededReadout (keepFirst : Keeps emitFirst C) (keepSecond : Keeps emitSecond (Later C before))
    (keepEarlier : ∀ j (h : History X before) v, Supported emitFirst h v → Supported emitFirst h (C (before+j) v))
    (accept : SeedHistory (S := S) (X := X) (K := K) before after → Bool) :
    measureProb (run C u (before+after))
      (univ.filter (fun y => accept (seededHistory seed emitFirst before emitSecond after y))) =
      ∑ l, if accept l then ‖seededBranch seed u C emitFirst before emitSecond after l‖ ^ 2 else 0 := by
  classical
  rw [seededTotal seed u C emitFirst before emitSecond after]
  exact measure_trace accept _
    (seededSupport seed u C emitFirst before emitSecond after keepSeed keepFirst keepSecond keepEarlier)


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
local notation "stepAt" => stage prep word H codes
local notation "prepared" => init prep word H

theorem native_seeded_readout (emits : 0 < (D).outputWidth)
    (before after : ℕ) (layout : count ⟨security,word.length⟩ = before + after)
    (tapeOf : Label prep word → S)
    (emitX : ℕ → Label prep word → X) (emitK : ℕ → Label prep word → K)
    (holdTape : ∀ j s v, SeedSupport tapeOf s v → SeedSupport tapeOf s (stepAt j v))
    (holdX : Keeps emitX stepAt) (holdK : Keeps emitK (Later stepAt before))
    (holdEarlier : ∀ j (h : History X before) v, Supported emitX h v → Supported emitX h (stepAt (before+j) v))
    (accept : SeedHistory (S := S) (X := X) (K := K) before after → Bool)
    (wired : ∀ y : Label prep word, (run stepAt prepared (before+after)).ofLp y ≠ 0 →
      y ⟨0, emits.trans_le (prep.circuit.wellFormed security word.length).output_le⟩ =
        accept (seededHistory tapeOf emitX before emitK after y)) :
    ((T).output word H true).toReal =
      ∑ h, if accept h then ‖seededBranch tapeOf prepared stepAt emitX before emitK after h‖ ^ 2 else 0 := by
  classical
  have head := output_head T word H emits
  dsimp only at head
  rw [head]
  rw [withSlots_run prep.circuit count codes countTime codesTime valid]
  change measureProb ((List.range (count ⟨security,word.length⟩)).foldl
    (fun v j => stepAt j v) prepared) _ = _
  rw [layout, ← run_fold, measure_support _ _ _ wired]
  exact seededReadout tapeOf prepared stepAt emitX before emitK after holdTape holdX holdK holdEarlier accept

end Ordinary

end EchoOT.HonestSimulation.Decision.Deferred
