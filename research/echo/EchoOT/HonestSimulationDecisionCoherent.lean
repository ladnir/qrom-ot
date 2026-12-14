module

public import EchoOT.HonestSimulationDecisionDriver
import all EchoOT.SenderLWE
import all CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform

/-!
# Born weights of a deferred native decision replay

A final physical basis label determines the private transcript history.
Individual native slots preserve previous labels. The readout theorem sums
the squared norms of the retained branches even when they are entangled
with unused wires.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC SenderLWE Cslib.Quantum Finset
open scoped BigOperators ENNReal

variable {Y L : Type} [Fintype Y] [Fintype L]

/-- Outcome-retaining branches of the physical state occupy disjoint
computational-basis support. -/
theorem measure_trace {read : Y → L} (accept : L → Bool)
    (branch : L → EuclideanSpace ℂ Y)
    (separate : ∀ l y, read y ≠ l → (branch l).ofLp y = 0) :
    measureProb (∑ l, branch l) (univ.filter (fun y => accept (read y))) =
      ∑ l, if accept l then ‖branch l‖ ^ 2 else 0 := by
  classical
  unfold measureProb
  simp only [sum_filter, WithLp.ofLp_sum, Finset.sum_apply]
  have own (y : Y) : (∑ l, (branch l).ofLp y) = (branch (read y)).ofLp y := by
    refine sum_eq_single _ (fun l _ ne => separate l y ne.symm) ?_
    simp
  have distribute (l : L) : (if accept l then ∑ y, ‖(branch l).ofLp y‖ ^ 2 else 0) =
      ∑ y, if accept l then ‖(branch l).ofLp y‖ ^ 2 else 0 := by
    cases accept l <;> simp
  simp only [own, EuclideanSpace.norm_sq_eq, distribute]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases marked : accept (read y) = true
  · simp only [marked, ↓reduceIte]
    symm
    let f (l : L) : ℝ := if accept l then ‖(branch l).ofLp y‖ ^ 2 else 0
    change (∑ l, f l) = ‖(branch (read y)).ofLp y‖ ^ 2
    have vanishes (l : L) (_ : l ∈ (univ : Finset L)) (ne : l ≠ read y) : f l = 0 := by
      simp [f, separate l y ne.symm]
    rw [sum_eq_single (read y) vanishes (fun hn => (hn (mem_univ (read y))).elim)]
    simp [f, marked]
  · simp only [Bool.not_eq_true] at marked
    simp only [marked, Bool.false_eq_true, ↓reduceIte]
    symm
    apply sum_eq_zero
    intro l _
    by_cases own : l = read y
    · subst l
      simp only [marked, Bool.false_eq_true, ↓reduceIte]
    · rw [separate l y (Ne.symm own)]
      simp

variable {O : Oracle} {n : ℕ}

/-- The ordinary test's first bit is a physical Born event. All other
measured prefix wires are ignored. -/
theorem output_head (test : NativeTest O n) (word : Word) (H : O.Table n)
    (emits : 0 < (test.circuit.description n word.length).outputWidth) :
    let F := test.circuit
    let D := F.description n word.length
    let inputs := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.arrowCongr (finCongr (test.inputWidth word.length)).symm (Equiv.refl Bool))
    let table (a : Fin D.queryWidth → Bool) : Fin D.responseWidth → Bool :=
      let a' := a ∘ (finCongr (test.queryWidth word.length)).symm
      O.encode n a' (H a') ∘ finCongr (test.responseWidth word.length)
    (test.output word H true).toReal =
      measureProb (F.run n word table (inputs test.advice))
        (univ.filter (fun y => y ⟨0, emits.trans_le (F.wellFormed n word.length).output_le⟩)) := by
  classical
  dsimp only
  unfold NativeTest.output
  dsimp only
  rw [UniformOracleCircuitFamily.output_eq]
  unfold measureOut
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  unfold measureProb
  rw [sum_filter, ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro y _
    have head : (List.ofFn fun i => y (Fin.castLEEmb (test.circuit.wellFormed n word.length).output_le i)).headD false =
        y ⟨0, emits.trans_le (test.circuit.wellFormed n word.length).output_le⟩ := by
      rw [List.headD_eq_getD]
      simp [emits]
    simp only [Function.comp_apply, head]
    split <;> simp_all [Cslib.Quantum.measure]
  · intro y _
    split
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

end EchoOT.HonestSimulation.Decision
