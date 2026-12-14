module

public import EchoOT.NativeReplayScheduler
import all EchoOT.DomainQuery
import all EchoOT.LocalUC
import all EchoOT.NativeReplayActors

/-!
# Recover the native joint state at the sender-game cut

The measured prefix pads the two private memories, then adds the scratch
buses used for inert slots and domain routing. Taking the corresponding
canonical amplitudes recovers the original native residual, including
its norm and its external reference.
-/

public section

namespace EchoOT.NativeSenderChoiceState

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplaySharedActivation
open CircuitSchedule

variable {O : Oracle} {n W : ℕ} {R : Type} [Fintype R]
variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z A : Controller O)
variable (zr : Z.workspace n ≤ W) (ar : A.workspace n ≤ W)

/-- Linear readback from the canonical memory positions. The identity
below applies to every retained branch of the original workspace. -/
noncomputable def recover : Space fits (Ref W R) →ₗ[ℂ] World Z A (R := R) n where
  toFun v := WithLp.toLp 2 fun (z,a,r) =>
    (relabel (Fin.castLEEmb fits)).symm v
      ((glue (Fin.castLEEmb ar) a (fun _ => false),r),glue (Fin.castLEEmb zr) z (fun _ => false))
  map_add' v u := by ext ⟨z,a,r⟩; simp
  map_smul' c v := by ext ⟨z,a,r⟩; simp

theorem recover_environmentMemory (v : World Z A (R := R) n) :
    recover fits Z A zr ar (environmentMemory fits Z A zr ar v) = v := by
  ext ⟨z,a,r⟩
  unfold recover environmentMemory
  change (relabel (Fin.castLEEmb fits)).symm
    (NativeReplaySignature.commonMemory (O := O) (n := n) fits zr (NativeReplayReference.pad ar (envOrder Z A v)))
    ((glue (Fin.castLEEmb ar) a (fun _ => false),r),glue (Fin.castLEEmb zr) z (fun _ => false)) = _
  rw [memory_apply fits ar zr]
  simp only [agreeOff_glue, and_self, ↓reduceIte, glue_comp]
  rfl

variable {X U : Type} {w : ℕ} [Fintype X] [Fintype U] [DecidableEq X]

private theorem scale_ne_zero (w : ℕ) : DomainQuery.scale w ≠ 0 := by
  intro bad
  have factor := DomainQuery.scale_factor w
  rw [bad] at factor
  norm_num at factor

/-- Read one known scratch amplitude and undo its normalization. -/
noncomputable def dropBus (d : X) : EuclideanSpace ℂ ((X × BitVec w) × U) →ₗ[ℂ] EuclideanSpace ℂ U :=
  (DomainQuery.scale w)⁻¹ • ClassicalPort.residual (d,0)

omit [Fintype X] [Fintype U] in
theorem dropBus_attach (d : X) (v : EuclideanSpace ℂ U) :
    dropBus (w := w) d (DomainQuery.attach d (DomainQuery.scale w) v) = v := by
  unfold dropBus
  rw [LinearMap.smul_apply, DomainQuery.slice_attach, ite_eq_left rfl, smul_smul,
    inv_mul_cancel₀ (scale_ne_zero w), one_smul]

end EchoOT.NativeSenderChoiceState
