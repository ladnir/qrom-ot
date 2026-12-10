module

public import EchoOT.ClassicalPort
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Foundations.Quantum.Measurement.ReadoutOverlap

/-!
# One classical port activation of a native uniform oracle circuit

The input is a classical bit word and a private quantum register of the width
declared by the generated circuit. The reply is its measured output prefix.
Each reply leaves a subnormalized state on the complementary wires, together
with any inaccessible reference. Further activations can act on this state.
-/

@[expose] public section

namespace EchoOT.CircuitPort

open Cslib.Quantum

private theorem fiber_norm {I O W : Type*} [Fintype I] [Fintype O] [Fintype W] [DecidableEq O]
    (e : I ≃ O × W) (ψ : EuclideanSpace ℂ I) (o : O) :
    ‖ClassicalPort.residual o (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e ψ)‖ ^ 2 =
      measureProb ψ (Finset.univ.filter (fun i => (e i).1 = o)) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, Finset.sum_filter]
  change (∑ w, ‖ψ (e.symm (o, w))‖ ^ 2) = _
  calc
    _ = ∑ ow : O × W, if ow.1 = o then ‖ψ (e.symm ow)‖ ^ 2 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    _ = _ := Fintype.sum_equiv e.symm _ _ fun ow => by simp

variable (F : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool)

abbrev Description := F.description n x.length
abbrev InputLabel := Fin (Description F n x).quantumInputWidth → Bool
abbrev Reply := Fin (Description F n x).outputWidth → Bool
abbrev Table := (Fin (Description F n x).queryWidth → Bool) →
  Fin (Description F n x).responseWidth → Bool

/-- The exact wire embedding used by the native family's output decoder. -/
abbrev replyWires : Fin (Description F n x).outputWidth ↪ Fin (Description F n x).width :=
  Fin.castLEEmb (F.wellFormed n x.length).output_le

/-- Basis labels of the retained wires, with the measured prefix removed. -/
abbrev Workspace := {j // ¬ ∃ i, replyWires F n x i = j} → Bool

noncomputable def activation (H : Table F n x) :
    EuclideanSpace ℂ (InputLabel F n x) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Reply F n x × Workspace F n x) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv (replyWires F n x))).toLinearIsometry.comp
    (F.run n x H)

noncomputable def branch (H : Table F n x) (o : Reply F n x) :
    EuclideanSpace ℂ (InputLabel F n x) →ₗ[ℂ] EuclideanSpace ℂ (Workspace F n x) :=
  (ClassicalPort.residual o).comp (activation F n x H).toLinearMap

/-- The public word has precisely its native terminal-readout probability.
The branch carries full residual amplitudes, including at probability zero. -/
theorem native_output_eq_branch (H : Table F n x) (ψ : EuclideanSpace ℂ (InputLabel F n x))
    (unit : ‖ψ‖ = 1) (o : Reply F n x) :
    F.output n x H ψ unit (List.ofFn o) = ENNReal.ofReal (‖branch F n x H o ψ‖ ^ 2) := by
  rw [F.output_eq, measureOut_eq_ofReal_measureProb]
  congr 1
  change _ = ‖ClassicalPort.residual o (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (splitEquiv (replyWires F n x)) (F.run n x H ψ))‖ ^ 2
  rw [fiber_norm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_inj,
    splitEquiv_apply_fst, replyWires, Function.comp_def]
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
    fun h => (Finset.mem_filter.mp h).2⟩

/-- Apply the circuit on the private register independently in each reference
basis row, retaining relative phases across all rows in one joint vector. -/
noncomputable def jointBranch {R : Type*} [Fintype R] (H : Table F n x) (o : Reply F n x) :
    EuclideanSpace ℂ (R × InputLabel F n x) →ₗ[ℂ] EuclideanSpace ℂ (R × Workspace F n x) where
  toFun ψ := WithLp.toLp 2 fun rw => branch F n x H o (ClassicalPort.residual rw.1 ψ) rw.2
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp

/-- The operation on the inaccessible reference is the identity, for every
joint input. An entangled state is allowed. -/
theorem reference_slice {R : Type*} [Fintype R] (H : Table F n x) (o : Reply F n x)
    (ψ : EuclideanSpace ℂ (R × InputLabel F n x)) (r : R) :
    ClassicalPort.residual r (jointBranch F n x H o ψ) =
      branch F n x H o (ClassicalPort.residual r ψ) := by ext; rfl

private theorem sum_residual {O W : Type*} [Fintype O] [Fintype W]
    (v : EuclideanSpace ℂ (O × W)) :
    ∑ o, ‖ClassicalPort.residual o v‖ ^ 2 = ‖v‖ ^ 2 := ClassicalPort.sum_weight v

/-- Summing the outcome weights recovers the incoming weight on the whole
joint register. The input may already be a subnormalized branch. -/
theorem joint_total {R : Type*} [Fintype R] (H : Table F n x)
    (ψ : EuclideanSpace ℂ (R × InputLabel F n x)) :
    ∑ o, ‖jointBranch F n x H o ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  calc
    _ = ∑ o, ∑ r, ‖ClassicalPort.residual r (jointBranch F n x H o ψ)‖ ^ 2 :=
      Finset.sum_congr rfl fun o _ => (sum_residual (jointBranch F n x H o ψ)).symm
    _ = ∑ r, ∑ o, ‖branch F n x H o (ClassicalPort.residual r ψ)‖ ^ 2 := by
      simp only [reference_slice]
      exact Finset.sum_comm
    _ = ∑ r, ‖ClassicalPort.residual r ψ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro r _
      change (∑ o, ‖ClassicalPort.residual o (activation F n x H (ClassicalPort.residual r ψ))‖ ^ 2) = _
      rw [sum_residual, LinearIsometry.norm_map]
    _ = _ := sum_residual ψ

/-- The native generator pays for the active wires and interpreted instructions.
The reference register contributes neither wires nor gates to the activation. -/
theorem activation_resources (F : UniformOracleCircuitFamily) :
    ∃ c d : ℕ, ∀ n (x : List Bool),
      (Description F n x).width + (Description F n x).instructions.length ≤
        c * (2 * n + x.length + 2) ^ d := by
  obtain ⟨c, d, bound⟩ := F.exists_resource_bound
  exact ⟨c, d, fun n x => bound n x.length⟩

end EchoOT.CircuitPort
