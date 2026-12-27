import QromOT.Concrete.Decoding.Moment

/-! # Subgaussianity of the exact centered discrete uniform

The ratio of the two hyperbolic sines retains the finite-population
correction in the variance. We prove its bound by differentiating on
the positive half-line and use symmetry for negative tilts. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

private theorem positive_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y).deriv.symm ▸ hp y (interior_subset hy))
  exact h0.ge.trans (m (Set.mem_Ici.mpr le_rfl) hx hx)

private theorem sinh_bound (x : ℝ) (hx : 0 ≤ x) :
    x * cosh x ≤ (1 + x^2/3) * sinh x := by
  have h (y : ℝ) (hy : 0 ≤ y) : 0 ≤ y * cosh y - sinh y := by
    refine positive_of_deriv (f := fun t => t * cosh t - sinh t)
      (f' := fun t => t * sinh t) (by simp) ?_ (fun z hz => mul_nonneg hz (sinh_nonneg_iff.mpr hz)) hy
    intro t
    convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
    ring
  rw [← sub_nonneg]
  refine positive_of_deriv (f := fun t => (1 + t^2/3) * sinh t - t * cosh t)
    (f' := fun t => t/3 * (t * cosh t - sinh t)) (by simp) ?_
    (fun t ht => mul_nonneg (by positivity) (h t ht)) hx
  intro t
  have d := (((hasDerivAt_id' t).pow 2).div_const 3).const_add 1
  convert (d.mul (hasDerivAt_sinh t)).sub ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)) using 1
  simp only [Pi.pow_apply]
  ring

private def normalized (x : ℝ) := sinh x / x * exp (-(x^2 / 6))

private theorem decreases : AntitoneOn normalized (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt normalized ((x*cosh x - (1+x^2/3)*sinh x) / x^2 * exp (-(x^2/6))) x := by
    have d := ((hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').mul
      ((((hasDerivAt_id' x).pow 2).div_const 6).neg.exp)
    convert d using 1
    · rfl
    simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply]
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x hx').deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sinh_bound x hx'.le)) (sq_nonneg _))
    (exp_pos _).le

private theorem sinh_scale {m t : ℝ} (hm : 1 ≤ m) (ht : 0 < t) :
    sinh (m*t) ≤ m * sinh t * exp ((m^2-1)*t^2/6) := by
  have hp : 0 < m := by linarith
  have h := decreases (show t ∈ Set.Ioi 0 from ht)
    (show m*t ∈ Set.Ioi 0 from mul_pos hp ht) (le_mul_of_one_le_left ht.le hm)
  unfold normalized at h
  rw [show (m^2-1)*t^2/6 = -(t^2/6) - -((m*t)^2/6) by ring, exp_sub]
  field_simp at h ⊢
  linarith

theorem discrete (m : ℕ) (hm : 0 < m) (x : ℝ) :
    (∑ i : Fin m, exp (x * ((i : ℝ) - ((m : ℝ)-1)/2))) / m ≤
      exp (((m : ℝ)^2-1) * x^2 / 24) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases lt_trichotomy x 0 with h|h|h
  · have E := DecBound.centred_sum_telescope m x
    have a := sinh_scale hm' (show 0 < -(x/2) by linarith)
    rw [mul_neg, sinh_neg,sinh_neg, neg_sq,← mul_div_assoc] at a
    rw [Real.sinh_eq,Real.sinh_eq] at a
    have hx := (Real.sinh_neg_iff.mpr (show x/2 < 0 by linarith))
    rw [Real.sinh_eq] at hx
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < -(exp (x/2) - exp (-(x/2))))
    rw [neg_mul,E]
    rw [show ((m:ℝ)^2-1)*x^2/24 = ((m:ℝ)^2-1)*(x/2)^2/6 by ring]
    linarith
  · subst x
    simp [hm.ne']
  · have E := DecBound.centred_sum_telescope m x
    have a := sinh_scale hm' (show 0 < x/2 by linarith)
    rw [← mul_div_assoc,Real.sinh_eq,Real.sinh_eq] at a
    have hx := (Real.sinh_pos_iff.mpr (show 0 < x/2 by linarith))
    rw [Real.sinh_eq] at hx
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < exp (x/2) - exp (-(x/2)))
    rw [E,show ((m:ℝ)^2-1)*x^2/24 = ((m:ℝ)^2-1)*(x/2)^2/6 by ring]
    linarith

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
