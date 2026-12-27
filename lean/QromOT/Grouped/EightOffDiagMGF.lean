import QromOT.Grouped.EightDetMGF

/-! # Exponential moments of zero-diagonal interactions -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix
variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Total squared row weight, with each ordered pair counted once. -/
def massSq (A : Matrix I I ℝ) := ∑ i, ∑ j, A i j ^ 2

def slope (v α L : ℝ) := remLog (2*v*α*L)/(2*L^2)

theorem offDiag {w x : Ω → ℝ} {v α L : ℝ} (hv : 0 < v)
    (hw : ∀ i, 0 ≤ w i) (h : Proxy w x v)
    (hα : 0 < α) (hL : 0 < L) (hz : 2*v*α*L < 1)
    {A : Matrix I I ℝ} (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (hr : ∀ i, ∑ j, |A i j| ≤ L) :
    (∑ y : I → Ω, (∏ i, w (y i)) * exp (α * energy A (x ∘ y))) ≤
      exp (slope v α L * massSq A) := by
  let a := 2*v*α
  let P : Matrix I I ℝ := 1 - a • A
  have ha : 0 < a := by unfold a; positivity
  have pd (i : I) : P i i = 1 := by simp [P,hd]
  have ps : P.IsHermitian := by
    ext i j
    simp only [P,conjTranspose_apply,star_trivial,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply]
    rw [hs]
    simp only [eq_comm (a:=j) (b:=i)]
  have pr (i : I) : ∑ j ∈ univ.erase i, |P i j| ≤ a*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr i) ha.le)
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun j hj => ?_
    simp [P,(mem_erase.mp hj).1.symm,abs_mul,abs_of_pos ha]
  obtain ⟨hp,hb⟩ := det_bound (mul_pos ha hL) hz ps pd pr
  have he (u : I → ℝ) : α * energy A u = score v P u := by
    unfold score P energy
    rw [sub_mulVec,one_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
      show u ⬝ᵥ u = normSq u by simp only [dotProduct,normSq,sq],smul_eq_mul]
    unfold a
    field_simp
    ring
  simp_rw [he]
  refine (vector_bound hv hw h I P hp (fun i => (pd i).le)).trans (hb.trans ?_)
  have tr : ((1-P)*(1-P)).trace = a^2 * massSq A := by
    rw [show 1-P = a • A from sub_sub_cancel _ _]
    simp only [trace,diag_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,massSq,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  rw [tr]
  apply le_of_eq
  congr 1
  change _ = remLog (a*L) / (2*L^2) * _
  field_simp

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
