module

public import EchoOT.HonestSimulationDecisionCoherent
import all EchoOT.NativeReplayFlatten

/-!
# Retain native branch labels in fixed time-indexed slots

The physical circuit never measures between slots. A label reader for
each slot describes which copy would have been measured. Prefix support
preservation prevents interference between different retained histories.
-/

public section

namespace EchoOT.HonestSimulation.Decision
namespace Deferred

open Cslib.Quantum NativeReplayFlatten Finset
open scoped BigOperators

variable {Y X : Type} [Fintype Y] [Fintype X]
abbrev Space (Y : Type) [Fintype Y] := EuclideanSpace ℂ Y

variable (read : ℕ → Y → X)

@[expose] def history : (n : ℕ) → Y → History X n
  | 0, _ => ()
  | n+1, y => (history n y, read n y)

variable (step : ℕ → Space Y →ₗᵢ[ℂ] Space Y)

@[expose] noncomputable def run (init : Space Y) : ℕ → Space Y
  | 0 => init
  | n+1 => step n (run init n)

@[expose] noncomputable def branch (init : Space Y) :
    (n : ℕ) → History X n → Space Y
  | 0, _ => init
  | n+1, (log,o) => by
    classical
    exact projOutcomes (fun y => read n y = o) (step n (branch init n log))

theorem run_fold (init : Space Y) (n : ℕ) :
    run step init n = (List.range n).foldl (fun u j => step j u) init := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, List.range_succ, List.foldl_append, ← ih]; rfl

theorem sum_branch (init : Space Y) (n : ℕ) :
    ∑ h : History X n, branch read step init n h = run step init n := by
  classical
  induction n with
  | zero =>
    change ∑ _ : Unit, init = init
    simp
  | succ n ih =>
    rw [run, ← ih, map_sum]
    change (∑ h : History X n × X, branch read step init (n+1) (h.1,h.2)) = _
    rw [Fintype.sum_prod_type (fun h : History X n × X => branch read step init (n+1) (h.1,h.2))]
    apply sum_congr rfl
    intro h _
    ext y
    simp only [branch, WithLp.ofLp_sum, Finset.sum_apply, projOutcomes_apply]
    rw [sum_eq_single (read n y)]
    · simp
    · intro x _ different
      simp [Ne.symm different]
    · simp


omit [Fintype X] in
/-- A private sampler's branch amplitude scales all later residuals without
changing the classical path. -/
theorem branch_smul (seed : ℂ) (v : Space Y) (n : ℕ) (h : History X n) :
    branch read step (seed • v) n h = seed • branch read step v n h := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨h,o⟩ := h
    classical
    rw [branch, branch, ih h, map_smul]
    ext y
    simp only [projOutcomes_apply, WithLp.ofLp_smul, Pi.smul_apply]
    split <;> simp


@[expose] def Supported {n : ℕ} (h : History X n) (v : Space Y) : Prop :=
  ∀ y, history read n y ≠ h → v.ofLp y = 0

/-- Any slot may write the current designated outcome and act coherently on
workspace. Earlier retained records survive the slot. -/
def Keeps : Prop :=
  ∀ n (h : History X n) (v : Space Y),
    Supported read h v → Supported read h (step n v)

omit [Fintype X] in
theorem supported_branch (keeps : Keeps read step)
    (init : Space Y) (n : ℕ) (h : History X n) :
    Supported read h (branch read step init n h) := by
  induction n with
  | zero =>
    intro y mismatch
    apply False.elim
    apply mismatch
    change () = h
    cases h
    rfl
  | succ n ih =>
    obtain ⟨h,o⟩ := h
    intro y mismatch
    classical
    rw [branch, projOutcomes_apply]
    by_cases latest : read n y = o
    · rw [ite_eq_left latest]
      apply keeps n h _ (ih h) y
      intro prior
      exact mismatch (Prod.ext prior latest)
    · exact ite_eq_right latest

theorem readout (keeps : Keeps read step) (init : Space Y)
    (n : ℕ) (accept : History X n → Bool) :
    measureProb (run step init n) (univ.filter (fun y => accept (history read n y))) =
      ∑ h : History X n, if accept h then ‖branch read step init n h‖ ^ 2 else 0 := by
  classical
  rw [← sum_branch read step init n]
  exact measure_trace accept _ (fun h => supported_branch read step keeps init n h)


section NativeTest

open LocalUC SenderLWE Turing.MultiTapeTM
variable {O : Oracle} {security : ℕ}
variable (prep : NativeTest O security)
variable (word : Word) (H : O.Table security)

local notation "D" => prep.circuit.description security word.length
abbrev Label := Fin (D).width → Bool

noncomputable def init : Space (Label prep word) :=
  let input := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (finCongr (prep.inputWidth word.length)).symm (Equiv.refl Bool))
  let table (a : Fin (D).queryWidth → Bool) : Fin (D).responseWidth → Bool :=
    let a' := a ∘ (finCongr (prep.queryWidth word.length)).symm
    O.encode security a' (H a') ∘ finCongr (prep.responseWidth word.length)
  prep.circuit.run security word table (input prep.advice)

noncomputable def stage (stepCodes : OracleInputSize → ℕ → OracleCircuit) (j : ℕ) :
    Space (Label prep word) →ₗᵢ[ℂ] Space (Label prep word) :=
  let table (a : Fin (D).queryWidth → Bool) : Fin (D).responseWidth → Bool :=
    let a' := a ∘ (finCongr (prep.queryWidth word.length)).symm
    O.encode security a' (H a') ∘ finCongr (prep.responseWidth word.length)
  (Circuit.eval (OracleCircuit.toCircuit (D).width table (stepCodes ⟨security,word.length⟩ j))).toLinearIsometry

variable (count : OracleInputSize → ℕ) (stepCodes : OracleInputSize → ℕ → OracleCircuit)
variable (countTime : ComputableInPolyTime count encOracleInputSize encUnary)
variable (stepTime : ComputableInPolyTime (fun x : OracleInputSize × ℕ => stepCodes x.1 x.2)
  (encPair encOracleInputSize encUnary) (encList encOracleGateCode))
variable (valid : ∀ n l j, j < count ⟨n,l⟩ → ∀ g ∈ stepCodes ⟨n,l⟩ j,
  g.WellFormed (prep.circuit.description n l).queryWidth
    (prep.circuit.description n l).responseWidth (prep.circuit.description n l).width)

local notation "T" => withSlotsTest prep count stepCodes countTime stepTime valid
local notation "slots" => count (OracleInputSize.mk security word.length)
local notation "ψ" => init prep word H
local notation "C" => stage prep word H stepCodes

theorem measure_support {Y : Type} [Fintype Y] (v : Space Y) (p q : Y → Bool)
    (same : ∀ y, v.ofLp y ≠ 0 → p y = q y) :
    measureProb v (univ.filter (fun y => p y)) = measureProb v (univ.filter (fun y => q y)) := by
  classical
  unfold measureProb
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases empty : v.ofLp y = 0
  · simp [empty]
  · rw [same y empty]

/-- This is the ordinary single-circuit decision experiment. Per-slot
preservation and the final bit routing suffice to identify its probability
with the sum of norms of the corresponding retained traces. -/
theorem native_readout (emits : 0 < (D).outputWidth) (read : ℕ → Label prep word → X)
    (keeps : Keeps read C) (accept : History X slots → Bool)
    (wired : ∀ y : Label prep word, (run C ψ slots).ofLp y ≠ 0 →
      y ⟨0, emits.trans_le (prep.circuit.wellFormed security word.length).output_le⟩ =
        accept (history read slots y)) :
    ((T).output word H true).toReal =
      ∑ h : History X slots, (if accept h then ‖branch read C ψ slots h‖ ^ 2 else 0) := by
  classical
  have head := output_head T word H emits
  dsimp only at head
  rw [head]
  rw [withSlots_run prep.circuit count stepCodes countTime stepTime valid]
  change measureProb ((List.range slots).foldl (fun v j => C j v) ψ) _ = _
  rw [← run_fold, measure_support _ _ _ wired]
  exact readout read C keeps ψ slots accept

end NativeTest

end Deferred
end EchoOT.HonestSimulation.Decision
