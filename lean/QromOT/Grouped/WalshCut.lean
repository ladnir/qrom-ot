import QromOT.Grouped.Walsh

/-! # A single parity check contracts the Walsh mass

Either slot can be invalid, and a check may also admit both slots.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
def cut (f : Cube I → ℝ) (a : Cube I) (q : ZMod 2 → Prop) (x : Cube I) : ℝ :=
  if q (a ⬝ᵥ x) then f x else 0

private theorem average_le (x y : ℝ) (p : ℝ) (hp : 1 ≤ p) :
    |(x + y)/2|^p ≤ (|x|^p + |y|^p)/2 := by
  have h := (convexOn_rpow hp).2 (show |x| ∈ Set.Ici (0:ℝ) from abs_nonneg x)
    (show |y| ∈ Set.Ici (0:ℝ) from abs_nonneg y) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) (le_trans h (le_of_eq (by ring)))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le x y]

private theorem coeff_cut (f : Cube I → ℝ) (a w : Cube I) (v : ZMod 2) :
    coeff (cut f a (· = v)) w = (coeff f w + sgn v * coeff f (w+a))/2 := by
  unfold coeff
  rw [mul_left_comm (sgn v), ← mul_add, mul_div_assoc,mul_sum _ _ (sgn v),←sum_add_distrib, sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [add_dotProduct,sgn_add]
  have h : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  unfold cut
  rcases h v with rfl|rfl <;> rcases h (a ⬝ᵥ x) with h'|h' <;> simp [h']

theorem cut_le (f : Cube I → ℝ) (a : Cube I) (q : ZMod 2 → Prop) (p : ℝ) (hp : 1 ≤ p) :
    mass p (cut f a q) ≤ mass p f := by
  by_cases all : ∀ v, q v
  · rw [show cut f a q = f by funext x; simp [cut,all]]
  by_cases some : ∃ v, q v
  · obtain ⟨v,hv⟩ := some
    push Not at all
    obtain ⟨u,hu⟩ := all
    have neq : u ≠ v := by intro h; exact hu (h.symm ▸ hv)
    have he : q = (· = v) := by
      funext z
      rcases (show ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b by decide) u v z neq with rfl|rfl
      · simp [hu,neq]
      · simp [hv]
    rw [he]
    unfold mass
    simp_rw [coeff_cut]
    refine le_trans (sum_le_sum fun w _ => average_le _ _ p hp) ?_
    simp only [abs_mul,abs_sgn,one_mul,← sum_div, sum_add_distrib]
    have hx := Equiv.sum_comp (Equiv.addRight a) (fun w => |coeff f w| ^ p)
    simp only [Equiv.coe_addRight] at hx
    rw [hx]
    exact le_of_eq (by ring)
  push Not at some
  have eq : cut f a q = fun _ => 0 := by funext x; simp [cut,some]
  rw [eq]
  have h : 0 < p := by linarith
  have he : mass p (fun _ : Cube I => 0) = 0 := by simp [mass, coeff, Real.zero_rpow h.ne']
  rw [he]
  exact sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem cuts_le {J : Type*} [Fintype J] (f : Cube I → ℝ) (a : J → Cube I)
    (q : J → ZMod 2 → Prop) (p : ℝ) (hp : 1 ≤ p) :
    mass p (fun x => if ∀ j, q j (a j ⬝ᵥ x) then f x else 0) ≤ mass p f := by
  suffices ∀ s : Finset J, mass p (fun x => if ∀ j ∈ s, q j (a j ⬝ᵥ x) then f x else 0) ≤
      mass p f by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    refine le_trans (le_of_eq ?_) (le_trans (cut_le _ (a j) (q j) p hp) ih)
    congr 1
    funext x
    simp [cut,ite_and]

end QromOT.BatchOT.Grouped.Walsh
