import QromOT.Grouped.PublicMiddle
import QromOT.Grouped.KeyEnds
/-! # The passive public-key switch leaves a fresh table

The address in the outer slice is fixed only after resampling the
inner slice. The two writes are disjoint.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable (k : S.First)

theorem commute (z : S.Masks) (T : S.Table) (v : S.Bank) :
    (innerBank k).write ((outerBank z).write T v.2) v.1 = put k z T v := by
  funext x
  by_cases e : ∃ i, (innerBank k).cell i = x
  · obtain ⟨i,rfl⟩ := e
    rw [Slice.at_cell,put_inner]
    rfl
  by_cases h : ∃ i, (outerBank z).cell i = x
  · obtain ⟨i,rfl⟩ := h
    rw [Slice.miss _ _ _ (not_exists.mp e),Slice.at_cell,put_outer]
    rfl
  rw [Slice.miss _ _ _ (not_exists.mp e),Slice.miss _ _ _ (not_exists.mp h),
    put_other _ _ _ _ (not_exists.mp e) (not_exists.mp h)]

theorem fresh_program (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 K, 𝔼 z, f (program k z T K) := by
  rw [Slice.resample (innerBank k) (fun T _ => f T),expect_comm]
  conv_rhs => rw [expect_comm]
  conv_rhs => arg 2; ext K; rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine Fintype.expect_equiv (Equiv.subRight (mask k)).symm _ _ fun y => ?_
  let z := ((Equiv.subRight (mask k)).symm y)
  rw [Slice.resample (outerBank z) (fun T _ => f ((innerBank k).write T y)),expect_comm]
  refine Fintype.expect_equiv (Equiv.subRight (fun j : S.Index => (k j.1).1)).symm _ _ fun x =>
    expect_congr rfl fun T _ => ?_
  have he : prescribe k z ((Equiv.subRight (fun j : S.Index => (k j.1).1)).symm x) = (y,x) :=
    Prod.ext ((Equiv.subRight (mask k)).apply_symm_apply y)
      ((Equiv.subRight (fun j : S.Index => (k j.1).1)).apply_symm_apply x)
  unfold program
  rw [he]
  exact congrArg f (commute k z T (y,x))

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
