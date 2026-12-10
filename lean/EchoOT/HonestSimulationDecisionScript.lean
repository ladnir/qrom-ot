module

public import EchoOT.HonestSimulationDecisionHistory
import all EchoOT.NativeReplayFlatten
import all EchoOT.NativeReplayTimeline

/-!
# Local compilation rules for the adaptive native schedule

Each physical slot implements one operation on every already selected
history. The lifts retain private registers and branch-dependent garbage.
Readout correctness follows by induction across the selected branches.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open Cslib.Quantum NativeReplayFlatten NativeReplayTimeline MeasuredQueries Hybrid
open scoped BigOperators

variable {Y A Z X B : Type} [Fintype Y] [Fintype A] [Fintype Z] [Fintype X] {w : ℕ}
variable (H : A → BitVec w) (idle : X) (p : Script A Z X w B)
variable (read : ℕ → Y → X) (step : ℕ → Deferred.Space Y →ₗᵢ[ℂ] Deferred.Space Y)

abbrev Carrier := Registers A w Z

/-- A local certificate for matching the state of a circuit slot to the
corresponding measured script instruction. Every output branch retains the
full linear residual, including any external reference. -/
structure ScriptLifting (cap : ℕ) where
  lift : ∀ n, History X n → Carrier (A := A) (w := w) (Z := Z) →ₗᵢ[ℂ] Deferred.Space Y
  localMap : ∀ n < cap, ∀ (h : History X n) (o : X) (v : Carrier (A := A) (w := w) (Z := Z)),
    open scoped Classical in
    projOutcomes (fun y => read n y = o) (step n (lift n h v)) =
      lift (n+1) (h,o) (NativeReplayTimeline.first (Script.control idle) H
        (state (Script.control idle) p h) o v)

theorem ScriptLifting.branch_matches {cap : ℕ}
    (S : ScriptLifting H idle p read step cap)
    (v : Carrier (A := A) (w := w) (Z := Z))
    (n : ℕ) (le : n ≤ cap) (h : History X n) :
    Deferred.branch read step (S.lift 0 () v) n h =
      S.lift n h (NativeReplayFlatten.residual (Script.control idle) p H v h) := by
  induction n with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨h,o⟩ := h
    classical
    rw [Deferred.branch, ih (by omega) h]
    exact S.localMap n (by omega) h o _

/-- The physical branch weights implement the terminal test of the actual
adaptive script, including short circuits padded with the idle outcome. -/
theorem ScriptLifting.score_matches {cap : ℕ}
    (S : ScriptLifting H idle p read step cap) (covers : p.within cap)
    (v : Carrier (A := A) (w := w) (Z := Z)) (bit : B → Bool) :
    ∑ h : History X cap,
        (if ((state (Script.control idle) p h).result.map bit).getD false then
          ‖Deferred.branch read step (S.lift 0 () v) cap h‖ ^ 2 else 0) =
      p.evaluate H (fun b u => if bit b then ‖u‖ ^ 2 else 0) v := by
  have zero (b : B) : (if bit b then ‖(0 : Carrier (A := A) (w := w) (Z := Z))‖ ^ 2 else 0) = 0 := by
    simp
  rw [Script.schedule_evaluate idle H p cap covers _ zero]
  classical
  apply Finset.sum_congr rfl
  intro h _
  rw [ScriptLifting.branch_matches H idle p read step S v cap le_rfl h, LinearIsometry.norm_map]
  cases (state (Script.control idle) p h).result <;> rfl

end EchoOT.HonestSimulation.Decision
