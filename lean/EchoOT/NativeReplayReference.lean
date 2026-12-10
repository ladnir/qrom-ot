module

public import EchoOT.NativeReplaySignature
import all EchoOT.LocalUC
import all EchoOT.CircuitPort

/-!
# Put inactive native memory on the common padded carrier

The active controller's circuit commutes with zero-padding the inactive
party's memory. The external reference is also retained, including all
coherences among its basis rows.
-/

public section

namespace EchoOT.NativeReplayReference

open Cslib.Quantum CircuitSchedule LocalUC

variable {R : Type} [Fintype R] {m W : ℕ}

private def regroup (R U V : Type) : ((U × R) × V) ≃ ((R × V) × U) :=
  ⟨fun ((u,r),v) => ((r,v),u), fun ((r,v),u) => ((u,r),v),
    fun ⟨⟨_,_⟩,_⟩ => rfl, fun ⟨⟨_,_⟩,_⟩ => rfl⟩

private noncomputable def relabelBasis {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V) :
    EuclideanSpace ℂ U ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

/-- Pad the inactive actor's register independently of both the active
actor and the external reference. -/
noncomputable def pad {V : Type} [Fintype V] (cap : m ≤ W) :
    EuclideanSpace ℂ ((LocalUC.Bits m × R) × V) →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((LocalUC.Bits W × R) × V) :=
  (relabelBasis (regroup R (LocalUC.Bits W) V)).symm.toLinearIsometry.comp
    ((joint (embedState (Fin.castLEEmb cap) (fun _ => false))).comp
      (relabelBasis (regroup R (LocalUC.Bits m) V)).toLinearIsometry)

open scoped Classical in
theorem pad_slice {V : Type} [Fintype V] (cap : m ≤ W)
    (v : EuclideanSpace ℂ ((LocalUC.Bits m × R) × V)) (other : LocalUC.Bits W) (r : R) :
    ClassicalPort.residual (other,r) (pad cap v) =
      if AgreeOff (Fin.castLEEmb cap) other (fun _ => false) then
        ClassicalPort.residual (other ∘ Fin.castLEEmb cap,r) v
      else 0 := by
  ext z
  change (ClassicalPort.residual (r,z) (joint (embedState (Fin.castLEEmb cap) (fun _ => false))
    (relabelBasis (regroup R (LocalUC.Bits m) V) v))).ofLp other = _
  rw [joint_slice, embedState_apply]
  split <;> rfl

section Native

variable {O : Oracle} (C : Controller O) (n : ℕ) (x : Word) (H : O.Table n)
variable (o : C.Outcome n x)

private noncomputable abbrev input :
    EuclideanSpace ℂ (C.Memory n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CircuitPort.InputLabel C.circuit n x) :=
  relabelBasis (Equiv.arrowCongr (finCongr (C.input_width n x.length)).symm (Equiv.refl Bool))

private noncomputable abbrev output :
    EuclideanSpace ℂ (CircuitPort.Workspace C.circuit n x) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (C.Memory n) :=
  relabelBasis (Equiv.arrowCongr (Controller.suffixWires C n x) (Equiv.refl Bool))

/-- The native residual operation on the active actor alone. -/
noncomputable def localBranch :
    EuclideanSpace ℂ (C.Memory n) →ₗ[ℂ] EuclideanSpace ℂ (C.Memory n) :=
  (output C n x).toLinearEquiv.toLinearMap.comp
    ((CircuitPort.branch C.circuit n x (C.table n x H) o).comp
      (input C n x).toLinearEquiv.toLinearMap)

theorem branch_slice {T : Type} [Fintype T] (v : EuclideanSpace ℂ (T × C.Memory n)) (r : T) :
    ClassicalPort.residual r (C.branch n x H o v) =
      localBranch C n x H o (ClassicalPort.residual r v) := by
  ext z
  unfold Controller.branch LocalUC.Controller.outputOrder LocalUC.Controller.inputOrder
    CircuitPort.jointBranch localBranch output input relabelBasis
  rfl

/-- Padding the inactive actor commutes with every actual measured outcome
of the active circuit. The same identity holds on the zero branch. -/
theorem pad_branch (cap : m ≤ W) (v : EuclideanSpace ℂ ((LocalUC.Bits m × R) × C.Memory n)) :
    C.branch n x H o (pad cap v) = pad cap (C.branch n x H o v) := by
  classical
  ext ⟨⟨other,r⟩,z⟩
  change (ClassicalPort.residual (other,r) (C.branch n x H o (pad cap v))) z =
    (ClassicalPort.residual (other,r) (pad cap (C.branch n x H o v))) z
  rw [branch_slice, pad_slice, pad_slice]
  by_cases clean : AgreeOff (Fin.castLEEmb cap) other (fun _ => false)
  · rw [ite_eq_left clean, ite_eq_left clean, branch_slice]
  · rw [ite_eq_right clean, ite_eq_right clean, map_zero]

end Native

end EchoOT.NativeReplayReference
