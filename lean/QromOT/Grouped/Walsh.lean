import QromOT.Grouped.Sender

/-! # Real Walsh coefficients on binary words

We normalize Fourier coefficients by the size of the cube. For an accepting
set this incorporates its probability into the distance bound.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


abbrev Cube (I : Type*) := I → ZMod 2

def sgn (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := ite_eq_left rfl
@[simp] theorem sgn_one : sgn 1 = -1 := ite_eq_right one_ne_zero
@[simp] theorem abs_sgn (x) : |sgn x| = 1 := by unfold sgn; split <;> norm_num

theorem sgn_add (x y) : sgn (x + y) = sgn x * sgn y := by
  have e : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases e x with rfl|rfl <;> rcases e y with rfl|rfl <;> simp [add_self_eq_zero_of_zmod2]

theorem sgn_sum {I : Type*} (s : Finset I) (f : I → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,sgn_add,ih]

variable {I : Type*} [Fintype I] [DecidableEq I]

def coeff (f : Cube I → ℝ) (w : Cube I) : ℝ :=
  (Fintype.card (Cube I) : ℝ)⁻¹ * ∑ x, f x * sgn (w ⬝ᵥ x)

def mass (p : ℝ) (f : Cube I → ℝ) := ∑ w, |coeff f w| ^ p

theorem witness {v : Cube I} (hv : v ≠ 0) : ∃ u, v ⬝ᵥ u = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  exact ⟨Pi.single j 1, by rw [dotProduct_single,mul_one]; exact zmod2_eq_one_of_ne_zero hj⟩

theorem orth (x y : Cube I) :
    ∑ w, sgn (w ⬝ᵥ x) * sgn (w ⬝ᵥ y) =
      if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  simp_rw [← sgn_add, ← dotProduct_add]
  split
  next h => simp [h,add_self_eq_zero_of_zmod2]
  next h =>
    obtain ⟨u,hu⟩ := witness (show x + y ≠ 0 from fun e => h (eq_of_add_eq_zero_of_zmod2 e))
    rw [dotProduct_comm] at hu
    have he := Equiv.sum_comp (Equiv.addRight u) (fun w => sgn (w ⬝ᵥ (x+y)))
    simp only [Equiv.coe_addRight,add_dotProduct,hu,sgn_add,sgn_one,mul_neg_one,
      Finset.sum_neg_distrib] at he
    linarith

theorem parseval (f : Cube I → ℝ) :
    (∑ w : Cube I, (∑ x, f x * sgn (w ⬝ᵥ x)) ^ 2) =
      Fintype.card (Cube I) * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ x, ∑ y, f x * f y * ∑ w, sgn (w ⬝ᵥ x) * sgn (w ⬝ᵥ y) := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro w _
      ring
    _ = _ := by simp [orth, mul_ite, mul_sum, sq, mul_comm]

theorem indicator_mass (f : Cube I → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    mass 2 f ≤ 1 := by
  have h : 0 < (Fintype.card (Cube I) : ℝ) := by positivity
  unfold mass coeff
  simp only [Real.rpow_two, sq_abs, mul_pow, ← mul_sum, parseval]
  have he : ∑ x, f x ^ 2 ≤ (Fintype.card (Cube I) : ℝ) := by
    simpa using sum_le_sum (s := univ) (f := fun x => f x ^ 2)
      (g := fun _ => (1:ℝ)) (fun i _ => by rcases hf i with hi|hi <;> simp [hi])
  field_simp
  exact he



end QromOT.BatchOT.Grouped.Walsh
