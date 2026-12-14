module

public import EchoOT.NativeReplay

/-!
# Retain all classical branches of a native measured replay

The transcript type follows the actual emitted alphabets. Each transcript
has its own final state and its own subnormalized quantum residual.
-/

public section

namespace EchoOT.NativeReplay.Tree

open Cslib.Quantum Finset
open scoped BigOperators Classical

variable {W B : Type} [Fintype W]

/-- Every leaf is indexed by its complete transcript, including emissions
that decode as an invalid action. -/
@[expose] def History : Tree W B → Type
  | .leaf _ => Unit
  | .observe (outcomes := _) _ _ next => Σ o, History (next o)

noncomputable instance historyFinite (tree : Tree W B) : Fintype tree.History := by
  induction tree with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | observe _ _ next ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Σ o, (next o).History))

@[expose] def result : (tree : Tree W B) → tree.History → B
  | .leaf b, _ => b
  | .observe (outcomes := _) _ _ next, h => result (next h.1) h.2

theorem every_result {p : B → Prop} (tree : Tree W B) (each : tree.every p) (h : tree.History) :
    p (tree.result h) := by
  induction tree with
  | leaf => exact each
  | observe c emit next ih => exact ih h.1 (each h.1) h.2

/-- A fixed transcript determines a linear operation on the full original
workspace, with the probabilities of its emissions included in the norm. -/
@[expose] noncomputable def residualMap : (tree : Tree W B) → tree.History →
    EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W
  | .leaf _, _ => LinearMap.id
  | .observe (outcomes := _) _ e next, h =>
    (residualMap (next h.1) h.2).comp ((ClassicalPort.residual h.1).comp e.toLinearMap)

theorem score_sum (tree : Tree W B) (read : B → EuclideanSpace ℂ W → ℝ) (ψ : EuclideanSpace ℂ W) :
    tree.score read ψ = ∑ h : tree.History, read (tree.result h) (tree.residualMap h ψ) := by
  induction tree generalizing ψ with
  | leaf b => change read b ψ = ∑ _ : Unit, read b ψ; simp
  | @observe X finite c emit next ih =>
    change (∑ o : X, (next o).score read (ClassicalPort.residual o (emit ψ))) =
      ∑ h : (Σ o : X, (next o).History),
        read ((next h.1).result h.2) ((next h.1).residualMap h.2 (ClassicalPort.residual h.1 (emit ψ)))
    rw [Fintype.sum_sigma]
    exact sum_congr rfl (fun o _ => ih o _)

theorem residual_total (tree : Tree W B) (ψ : EuclideanSpace ℂ W) :
    ∑ h : tree.History, ‖tree.residualMap h ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [← tree.score_sum (fun _ v => ‖v‖ ^ 2) ψ]
  induction tree generalizing ψ with
  | leaf => rfl
  | observe _ emit next ih =>
    simp only [score, ih]
    simpa only [ClassicalPort.emit, LinearIsometry.norm_map] using ClassicalPort.sum_weight (emit ψ)

/-- A finite transcript register retains the same residual on every leaf. -/
noncomputable def readout (tree : Tree W B) :
    EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (tree.History × W) where
  toFun ψ := WithLp.toLp 2 fun hw => tree.residualMap hw.1 ψ hw.2
  map_add' ψ φ := by ext p; simp
  map_smul' c ψ := by ext p; simp
  norm_map' ψ := by
    let v : EuclideanSpace ℂ (tree.History × W) := WithLp.toLp 2 fun hw => tree.residualMap hw.1 ψ hw.2
    apply (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg ψ)).mp
    exact (ClassicalPort.sum_weight v).symm.trans (tree.residual_total ψ)

theorem readout_residual (tree : Tree W B) (ψ : EuclideanSpace ℂ W) (h : tree.History) :
    ClassicalPort.residual h (tree.readout ψ) = tree.residualMap h ψ := by
  unfold readout
  rfl

/-- A decision depending on the final classical result has exactly the
same acceptance weight in the terminal readout. -/
theorem readout_event (tree : Tree W B) (yes : B → Bool) (ψ : EuclideanSpace ℂ W) :
    measureProb (tree.readout ψ) (univ.filter fun hw => yes (tree.result hw.1)) =
      tree.score (fun b v => if yes b then ‖v‖ ^ 2 else 0) ψ := by
  rw [tree.score_sum]
  simp only [measureProb, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  by_cases accepted : yes (tree.result h) = true
  ·
    simp only [accepted, ↓reduceIte]
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  · simp [accepted]

/-- Changing the continuation at a measured cut pays the branchwise loss
on the actual retained workspace, weighted by that branch's Born mass. -/
theorem score_gap (tree : Tree W B) (f g : B → EuclideanSpace ℂ W → ℝ) (loss : B → ℝ)
    (ψ : EuclideanSpace ℂ W)
    (bound : ∀ h (v : EuclideanSpace ℂ W),
      |f (tree.result h) v - g (tree.result h) v| ≤ loss (tree.result h) * ‖v‖ ^ 2) :
    |tree.score f ψ - tree.score g ψ| ≤
      ∑ h : tree.History, loss (tree.result h) * ‖tree.residualMap h ψ‖ ^ 2 := by
  rw [tree.score_sum f, tree.score_sum g, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => bound h _)

end EchoOT.NativeReplay.Tree
