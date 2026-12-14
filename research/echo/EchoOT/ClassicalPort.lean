module

public import CslibFrontier.Foundations.Quantum.Measurement

/-!
# Measuring a classical message while retaining the workspace

The state before a send has registers for the outgoing label and the joint
workspace. The latter may include a private reference register. Each
label selects its unnormalized workspace vector. Its squared norm already
includes the probability of the observed history, including at weight zero.
-/

@[expose] public section

namespace EchoOT.ClassicalPort

open Cslib.Quantum

variable {Out W V : Type*}

/-- On a classical send, keep all workspace amplitudes with the observed label. -/
noncomputable def residual (o : Out) :
    EuclideanSpace ℂ (Out × W) →ₗ[ℂ] EuclideanSpace ℂ W where
  toFun ψ := WithLp.toLp 2 fun w => ψ (o, w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem residual_apply (ψ : EuclideanSpace ℂ (Out × W)) (o : Out) (w : W) :
    (residual o ψ) w = ψ (o, w) := rfl

variable [Fintype W]

/-- The Born weight and the unnormalized state returned on outcome `o`. -/
noncomputable def emit (ψ : EuclideanSpace ℂ (Out × W)) (o : Out) :
    ℝ × EuclideanSpace ℂ W := (‖residual o ψ‖ ^ 2, residual o ψ)

theorem weight_eq_born (ψ : EuclideanSpace ℂ (Out × W)) (o : Out) :
    (emit ψ o).1 = measureProb ψ ({o} ×ˢ (Finset.univ : Finset W)) := by
  classical
  simp [emit, EuclideanSpace.norm_sq_eq, measureProb]

variable [Fintype Out] [Fintype V]

theorem sum_weight (ψ : EuclideanSpace ℂ (Out × W)) : ∑ o, (emit ψ o).1 = ‖ψ‖ ^ 2 := by
  simp [emit, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- The next activation acts on the retained branch. Its isometry may depend
on the classical message, including a deterministic routing decision. -/
noncomputable def continueWith
    (U : Out → EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (ψ : EuclideanSpace ℂ (Out × W)) (o : Out) : EuclideanSpace ℂ V :=
  U o (emit ψ o).2

/-- Retain the readout label in a transcript register for a subsequent
computational-basis measurement. The next operation acts within each label. -/
noncomputable def recorded
    (U : Out → EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (ψ : EuclideanSpace ℂ (Out × W)) : EuclideanSpace ℂ (Out × V) :=
  WithLp.toLp 2 fun ow => continueWith U ψ ow.1 ow.2

/-- With the transcript retained and the terminal test allowed to depend on it,
the Born probability is the sum of the subnormalized branch probabilities. -/
theorem recorded_event [DecidableEq V]
    (U : Out → EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (ψ : EuclideanSpace ℂ (Out × W)) (event : Out → Finset V) :
    measureProb (recorded U ψ) (Finset.univ.filter fun ov => ov.2 ∈ event ov.1) =
      ∑ o, measureProb (continueWith U ψ o) (event o) := by
  classical
  simp only [measureProb, Finset.sum_filter, Fintype.sum_prod_type, recorded, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Finset.sum_filter]
  simp

/-- After a second classical emission, summing the joint weights over both
messages recovers the initial weight. The second workspace can retain a
reference entangled across either activation. -/
theorem second_emission_total {Next : Type*} [Fintype Next]
    (U : Out → EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Next × V))
    (ψ : EuclideanSpace ℂ (Out × W)) :
    ∑ o, ∑ n, (emit (continueWith U ψ o) n).1 = ‖ψ‖ ^ 2 := by
  calc
    _ = ∑ o, ‖continueWith U ψ o‖ ^ 2 :=
      Finset.sum_congr rfl fun o _ => sum_weight (continueWith U ψ o)
    _ = ∑ o, (emit ψ o).1 := by simp only [continueWith, LinearIsometry.norm_map, emit]
    _ = _ := sum_weight ψ

end EchoOT.ClassicalPort
