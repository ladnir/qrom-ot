module

public import EchoOT.GlobalOracle
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# One coherent query to a reprogrammed session-local oracle

An amplitude is indexed by address, XOR target and workspace. The workspace
can include a reference entangled with the query registers. All bounds hold
for unnormalized vectors as well. For a unit vector, the mass at an address
is its measurement probability before the query.
-/

public section

namespace EchoOT.QueryAmplitude

variable {X : Type u} {Z : Type v} {w : Nat}

abbrev State (X : Type u) (w : Nat) (Z : Type v) := X → BitVec w → Z → ℂ

/-- The basis permutation is its own inverse, so its pullback also gives
the forward action on amplitudes. -/
def applyQuery (H : X → BitVec w) (ψ : State X w Z) : State X w Z :=
  fun x y z =>
    let label := GlobalOracle.basisPermutation H (x, y)
    ψ label.1 label.2 z

@[simp] theorem applyQuery_at (H : X → BitVec w) (ψ : State X w Z)
    (x : X) (y : BitVec w) (z : Z) :
    applyQuery H ψ x y z = ψ x (y ^^^ H x) z := by
  simp only [applyQuery, GlobalOracle.basisPermutation_apply]

private def xorPerm (d : BitVec w) : Equiv.Perm (BitVec w) where
  toFun y := y ^^^ d
  invFun y := y ^^^ d
  left_inv y := by simp [BitVec.xor_assoc]
  right_inv y := by simp [BitVec.xor_assoc]

private theorem diff_bound (a b : ℂ) :
    Complex.normSq (a - b) ≤ 2 * (Complex.normSq a + Complex.normSq b) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]

instance bitVecFintype (k : Nat) : Fintype (BitVec k) :=
  Fintype.ofEquiv (Fin (2 ^ k)) {
    toFun := BitVec.ofFin
    invFun := BitVec.toFin
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

variable [Fintype Z]

@[expose] def mass (ψ : State X w Z) (x : X) : ℝ :=
  ∑ y, ∑ z, Complex.normSq (ψ x y z)

@[expose] def distanceSq [Fintype X] (ψ φ : State X w Z) : ℝ :=
  ∑ x, ∑ y, ∑ z, Complex.normSq (ψ x y z - φ x y z)

theorem distanceSq_eq [Fintype X] [fin : Fintype (BitVec w)] (ψ φ : State X w Z) :
    distanceSq ψ φ = ∑ x, ∑ y, ∑ z, Complex.normSq (ψ x y z - φ x y z) := by
  have instEq : fin = bitVecFintype w := Subsingleton.elim _ _
  subst fin
  rfl

@[simp] theorem mass_applyQuery (H : X → BitVec w) (ψ : State X w Z) (x : X) :
    mass (applyQuery H ψ) x = mass ψ x := by
  simp only [mass, applyQuery_at]
  exact Equiv.sum_comp (xorPerm (H x)) (fun y => ∑ z, Complex.normSq (ψ x y z))

/-- Both query gates preserve the mass in each address row. -/
theorem row_bound (H G : X → BitVec w) (ψ : State X w Z) (x : X) :
    (∑ y, ∑ z, Complex.normSq (applyQuery H ψ x y z - applyQuery G ψ x y z)) ≤
      4 * mass ψ x := by
  calc
    _ ≤ ∑ y, ∑ z, 2 * (Complex.normSq (applyQuery H ψ x y z) +
        Complex.normSq (applyQuery G ψ x y z)) :=
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => diff_bound _ _
    _ = 2 * (mass (applyQuery H ψ) x + mass (applyQuery G ψ) x) := by
      simp only [mass, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by rw [mass_applyQuery, mass_applyQuery]; ring

/-- Reprogramming only at `point` changes the output amplitudes by squared
Euclidean distance at most four times the input query mass there. -/
theorem one_query_reprogramming [Fintype X] (H G : X → BitVec w)
    (point : X) (same : ∀ x, x ≠ point → H x = G x) (ψ : State X w Z) :
    distanceSq (applyQuery H ψ) (applyQuery G ψ) ≤ 4 * mass ψ point := by
  classical
  unfold distanceSq
  rw [Finset.sum_eq_single point]
  · exact row_bound H G ψ point
  · intro x _ hx
    simp [same x hx]
  · simp

/-- With zero input weight at the changed address, both oracle calls
produce exactly the same vector, including the workspace. -/
theorem same_state_of_zero_mass (H G : X → BitVec w) (point : X)
    (same : ∀ x, x ≠ point → H x = G x) (ψ : State X w Z) (zero : mass ψ point = 0) :
    applyQuery H ψ = applyQuery G ψ := by
  have rowZero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
    Finset.sum_nonneg (fun z _ => Complex.normSq_nonneg (ψ point y z)))).mp zero
  have ampZero (y : BitVec w) (z : Z) : ψ point y z = 0 :=
    Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => Complex.normSq_nonneg (ψ point y z))).mp (rowZero y (Finset.mem_univ y))
        z (Finset.mem_univ z))
  funext x y z
  by_cases hx : x = point
  · subst x
    simp [ampZero]
  · simp [same x hx]

theorem mass_nonneg (ψ : State X w Z) (x : X) : 0 ≤ mass ψ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Each nonce determines a distinct address. Summing the one-query costs
with the same initial state charges each address mass at most once. -/
theorem sum_nonce_distanceSq {N : Type*} [Fintype N] [Fintype X]
    (address : N ↪ X) (H : X → BitVec w) (G : N → X → BitVec w)
    (same : ∀ n x, x ≠ address n → H x = G n x) (ψ : State X w Z) :
    (∑ n, distanceSq (applyQuery H ψ) (applyQuery (G n) ψ)) ≤ 4 * ∑ x, mass ψ x := by
  classical
  have subsetBound : (∑ n, mass ψ (address n)) ≤ ∑ x, mass ψ x := by
    calc
      _ = ∑ x ∈ Finset.univ.image address, mass ψ x :=
        (Finset.sum_image (fun _ _ _ _ h => address.injective h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mass_nonneg ψ x)
  calc
    _ ≤ ∑ n, 4 * mass ψ (address n) := Finset.sum_le_sum
      (fun n _ => one_query_reprogramming H (G n) (address n) (same n) ψ)
    _ = 4 * ∑ n, mass ψ (address n) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left subsetBound (by norm_num)

/-- For a fresh uniform nonce and a normalized pre-query state independent
of that nonce, the expected squared change is at most four over the nonce
space size. -/
theorem mean_nonce_distanceSq {N : Type*} [Fintype N] [Nonempty N] [Fintype X]
    (address : N ↪ X) (H : X → BitVec w) (G : N → X → BitVec w)
    (same : ∀ n x, x ≠ address n → H x = G n x) (ψ : State X w Z)
    (normalized : ∑ x, mass ψ x = 1) :
    (∑ n, distanceSq (applyQuery H ψ) (applyQuery (G n) ψ)) / (Fintype.card N : ℝ) ≤
      4 / (Fintype.card N : ℝ) := by
  have bound := sum_nonce_distanceSq address H G same ψ
  rw [normalized, mul_one] at bound
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mpr bound

end EchoOT.QueryAmplitude
