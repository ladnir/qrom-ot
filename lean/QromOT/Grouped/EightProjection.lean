import QromOT.Grouped.EightCorrelation
import QromOT.Grouped.EightSpectrum

/-! # Linear tests of the physical polynomial errors -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000


def project (s : Axis → ℝ) (u : ZRing) := ∑ i, s i * (u.coeffs i : ℝ)

theorem project_add (s : Axis → ℝ) (u v : ZRing) :
    project s (u+v) = project s u + project s v := by
  simp only [project,Negacyclic.coeffs_add,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

theorem project_sub (s : Axis → ℝ) (u v : ZRing) :
    project s (u-v) = project s u - project s v := by
  simp only [project,Negacyclic.coeffs_sub,Pi.sub_apply,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem project_smul (s : Axis → ℝ) (k : ℤ) (u : ZRing) :
    project s (k • u) = k * project s u := by
  simp only [project,Negacyclic.coeffs_smul,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

private theorem shift (a : Axis → ℤ) (i j : Axis) :
    ((rotMatrix a (i+j) i : ℤ) : ℝ) = wrap i j * (a j : ℝ) := by
  simp only [rotMatrix,Matrix.of_apply,wrap]
  have : (i+j).val = if i.val+j.val < 512 then i.val+j.val else i.val+j.val-512 := by
    rw [Fin.val_add]; split <;> omega
  split_ifs with h g
  · rw [one_mul]
    congr 2; exact Fin.ext (by dsimp only; split at this <;> omega)
  · omega
  · omega
  · rw [Int.cast_neg,neg_one_mul]
    congr 3; exact Fin.ext (by dsimp only; split at this <;> omega)

theorem project_product (s : Axis → ℝ) (u v : ZRing) :
    project s (u*v) = (conv s *ᵥ (fun i => (u.coeffs i : ℝ))) ⬝ᵥ (fun i => (v.coeffs i : ℝ)) := by
  simp only [project,Negacyclic.coeffs_mul,negacyclicMul,Matrix.mulVec,dotProduct,
    Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_shift i,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [shift,conv,Matrix.of_apply]
  ring

theorem secret_lift (x : Lattice.Draw) :
    (fun i => ((centered (Lattice.poly x)).coeffs i : ℝ)) = trit ∘ x := by
  funext i
  simp only [centered,Lattice.poly,Negacyclic.coeffs_ofCoeffs,Function.comp_apply,
    Lattice.ternary,trit]
  have v : (-1 : ZMod q).val = 21612 := by decide
  have v' : (1 : ZMod q).val = 1 := by decide
  split_ifs <;> norm_num [v,v'] at *

theorem project_scalar (s : Axis → ℝ) (x : Lattice.Draw) (v : ZRing)
    (a : ℝ) (y : Axis → ℝ) (hy : ∀ i, y i = a * (v.coeffs i : ℝ)) :
    a * project s (centered (Lattice.poly x) * v) =
      (conv s *ᵥ (trit ∘ x)) ⬝ᵥ y := by
  rw [project_product,secret_lift,show y = a • (fun i => (v.coeffs i : ℝ)) from funext hy,dotProduct_smul,smul_eq_mul]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
