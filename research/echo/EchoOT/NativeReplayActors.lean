module

public import EchoOT.NativeReplaySharedActivation
import all EchoOT.LocalUC
import all EchoOT.NativeReplaySignature

/-!
# Switch the active actor on one common padded carrier

Each private controller memory is independently zero-padded. A basis
wire swap puts the scheduled actor in the active block and places the
other actor alongside the inaccessible reference. The active oracle,
gates and measurements operate on that block.
-/

public section

namespace EchoOT.NativeReplayActors

open Cslib.Quantum LocalUC CircuitSchedule NativeReplay NativeReplaySignature
open NativeReplaySharedActivation
open scoped BigOperators

variable {O : Oracle} {n W : ℕ} {R : Type} [Fintype R]
variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z A : Controller O)
variable (zRoom : Z.workspace n ≤ W) (aRoom : A.workspace n ≤ W)

abbrev Ref (W : ℕ) (R : Type) := LocalUC.Bits W × R

noncomputable def environmentMemory (v : World Z A (R := R) n) : Space fits (Ref W R) :=
  commonMemory (O := O) (n := n) fits zRoom (NativeReplayReference.pad aRoom (envOrder Z A v))

noncomputable def sideMemory (v : World Z A (R := R) n) : Space fits (Ref W R) :=
  commonMemory (O := O) (n := n) fits aRoom (NativeReplayReference.pad zRoom (sideOrder Z A v))

private def switchLabel (W : ℕ) (R : Type) : Equiv.Perm (Ref W R × LocalUC.Bits W) :=
  ⟨fun ((u,r),v) => ((v,r),u), fun ((u,r),v) => ((v,r),u),
    fun ⟨⟨_,_⟩,_⟩ => rfl, fun ⟨⟨_,_⟩,_⟩ => rfl⟩

noncomputable def swap : Space fits (Ref W R) ≃ₗᵢ[ℂ] Space fits (Ref W R) :=
  (relabel (Fin.castLEEmb fits)).symm.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (switchLabel W R)).trans
      (relabel (Fin.castLEEmb fits)))

section Coordinates

open scoped Classical in
theorem memory_apply {m k : ℕ} (ma : m ≤ W) (mk : k ≤ W)
    (v : EuclideanSpace ℂ ((LocalUC.Bits m × R) × LocalUC.Bits k))
    (other active : LocalUC.Bits W) (r : R) :
    ((relabel (Fin.castLEEmb fits)).symm
      (commonMemory (O := O) (n := n) fits mk (NativeReplayReference.pad ma v))) ((other,r),active) =
      if AgreeOff (Fin.castLEEmb mk) active (fun _ => false) ∧
        AgreeOff (Fin.castLEEmb ma) other (fun _ => false) then
        v ((other ∘ Fin.castLEEmb ma,r),active ∘ Fin.castLEEmb mk)
      else 0 := by
  unfold commonMemory
  rw [LinearIsometryEquiv.symm_apply_apply]
  change ((ClassicalPort.residual (other,r) (joint (embedState (Fin.castLEEmb mk) (fun _ => false))
    (NativeReplayReference.pad ma v))).ofLp active) = _
  rw [joint_slice, embedState_apply, NativeReplayReference.pad_slice]
  by_cases offActive : AgreeOff (Fin.castLEEmb mk) active (fun _ => false) <;>
    by_cases offOther : AgreeOff (Fin.castLEEmb ma) other (fun _ => false) <;>
    simp [offActive,offOther]

theorem swap_environment (v : World Z A (R := R) n) :
    (swap (R := R) fits) (environmentMemory fits Z A zRoom aRoom v) =
      sideMemory fits Z A zRoom aRoom v := by
  apply (relabel (Fin.castLEEmb fits)).symm.injective
  unfold swap
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  ext ⟨⟨left,r⟩,right⟩
  change (relabel (Fin.castLEEmb fits)).symm (environmentMemory fits Z A zRoom aRoom v) ((right,r),left) =
    (relabel (Fin.castLEEmb fits)).symm (sideMemory fits Z A zRoom aRoom v) ((left,r),right)
  unfold environmentMemory sideMemory
  rw [memory_apply, memory_apply]
  by_cases a : AgreeOff (Fin.castLEEmb aRoom) right (fun _ => false)
  · by_cases z : AgreeOff (Fin.castLEEmb zRoom) left (fun _ => false)
    · simp [a,z]
      rfl
    · simp [a,z]
  · simp [a]

theorem swap_symm_side (v : World Z A (R := R) n) :
    (swap (R := R) fits).symm (sideMemory fits Z A zRoom aRoom v) =
      environmentMemory fits Z A zRoom aRoom v := by
  rw [← swap_environment fits Z A zRoom aRoom v, LinearIsometryEquiv.symm_apply_apply]

end Coordinates

section Activation

variable {B : Type}
variable (x : Word) (H : O.Table n)
variable (next : LocalUC.Bits W → Timeline fits (Ref W R) B)
variable (read : B → Space fits (Ref W R) → ℝ) (zero : ∀ b, read b 0 = 0)
variable (v : World Z A (R := R) n)

include zero

theorem environment_evaluate (room : (CircuitPort.Description Z.circuit n x).width ≤ W) :
    (NativeReplaySharedActivation.activation fits Z x room next).evaluate (sessionTable O n H) read
        (environmentMemory fits Z A zRoom aRoom v) =
      ∑ o : Z.Outcome n x, (next (token Z x o)).evaluate (sessionTable O n H) read
        (environmentMemory fits Z A zRoom aRoom (envBranch Z A x H o v)) := by
  unfold environmentMemory
  rw [NativeReplaySharedActivation.evaluate fits Z x room next H read zero zRoom]
  apply Finset.sum_congr rfl
  intro o _
  rw [NativeReplayReference.pad_branch]
  unfold envBranch
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem side_evaluate (room : (CircuitPort.Description A.circuit n x).width ≤ W) :
    (NativeReplaySharedActivation.activation fits A x room next).evaluate (sessionTable O n H) read
        (sideMemory fits Z A zRoom aRoom v) =
      ∑ o : A.Outcome n x, (next (token A x o)).evaluate (sessionTable O n H) read
        (sideMemory fits Z A zRoom aRoom (sideBranch Z A x H o v)) := by
  unfold sideMemory
  rw [NativeReplaySharedActivation.evaluate fits A x room next H read zero aRoom]
  apply Finset.sum_congr rfl
  intro o _
  rw [NativeReplayReference.pad_branch]
  unfold sideBranch
  rw [LinearIsometryEquiv.apply_symm_apply]

end Activation

end EchoOT.NativeReplayActors
