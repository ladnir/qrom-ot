import QromOT.Grouped.EightPublicFlip
/-! # The passive public-key switch leaves a fresh table

The address in the outer slice is fixed only after resampling the
inner slice. The two writes are disjoint.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable (k : S.KeysMsg)

theorem commute (z : S.Masks) (T : S.Book) (v : S.KeyBank) :
    (innerBank k).write ((outerBank z).write T v.2) v.1 = put k z T v := by
  funext x
  by_cases e : ∃ i, (innerBank k).cell i = x
  · obtain ⟨i,rfl⟩ := e
    rw [Grouped.Slice.at_cell,put_inner]
    rfl
  by_cases h : ∃ i, (outerBank z).cell i = x
  · obtain ⟨i,rfl⟩ := h
    rw [Grouped.Slice.miss _ _ _ (not_exists.mp e),Grouped.Slice.at_cell,put_outer]
    rfl
  rw [Grouped.Slice.miss _ _ _ (not_exists.mp e),Grouped.Slice.miss _ _ _ (not_exists.mp h),
    put_other _ _ _ _ (not_exists.mp e) (not_exists.mp h)]

theorem fresh_program (f : S.Book → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 K, 𝔼 z, f (program k z T K) := by
  rw [Grouped.Slice.resample (innerBank k) (fun T _ => f T),expect_comm]
  conv_rhs => rw [expect_comm]
  conv_rhs => arg 2; ext K; rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine Fintype.expect_equiv (Equiv.subRight (keyMask k)).symm _ _ fun y => ?_
  let z := ((Equiv.subRight (keyMask k)).symm y)
  rw [Grouped.Slice.resample (outerBank z) (fun T _ => f ((innerBank k).write T y)),expect_comm]
  refine Fintype.expect_equiv (Equiv.subRight (fun j : S.CellIndex => (k j.1).1)).symm _ _ fun x =>
    expect_congr rfl fun T _ => ?_
  have he : prescribe k z ((Equiv.subRight (fun j : S.CellIndex => (k j.1).1)).symm x) = (y,x) :=
    Prod.ext ((Equiv.subRight (keyMask k)).apply_symm_apply y)
      ((Equiv.subRight (fun j : S.CellIndex => (k j.1).1)).apply_symm_apply x)
  unfold program
  rw [he]
  exact congrArg f (commute k z T (y,x))

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
