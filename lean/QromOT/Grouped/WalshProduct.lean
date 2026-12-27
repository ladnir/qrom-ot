import QromOT.Grouped.WalshEight

/-! # Products of groups and changes of coordinates -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


variable {G I J : Type*} [Fintype I] [Fintype G] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq G]

omit [DecidableEq G] [DecidableEq I] in
def blocks (f : G → Cube I → ℝ) (x : Cube (G × I)) : ℝ :=
  ∏ i, f i (fun j => x (i,j))

theorem mass_reindex (p : ℝ) (e : J ≃ I) (f : Cube I → ℝ) :
    mass p (fun x : Cube J => f (x ∘ e.symm)) = mass p f := by
  let E := e.arrowCongr (Equiv.refl (ZMod 2))
  refine Fintype.sum_equiv E _ _ fun w => ?_
  have he : coeff (fun x => f (x ∘ e.symm)) w = coeff f (E w) := by
    unfold coeff
    rw [Fintype.card_congr E]
    congr 1
    apply Fintype.sum_equiv E
    intro x
    have hx : w ⬝ᵥ x = E w ⬝ᵥ E x := by
      exact (Equiv.sum_comp e.symm (fun i => w i * x i)).symm
    rw [hx]
    rfl
  rw [he]

theorem blocks_coeff (f : G → Cube I → ℝ) (w : Cube (G × I)) :
    coeff (blocks f) w = ∏ i, coeff (f i) (fun j => w (i,j)) := by
  let E : Cube (G × I) ≃ (G → Cube I) := Equiv.curry G I (ZMod 2)
  unfold coeff
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_congr E,
    Fintype.card_fun,Nat.cast_pow,inv_pow,Fintype.prod_sum]
  congr 1
  apply Fintype.sum_equiv E
  intro x
  unfold blocks dotProduct
  rw [Fintype.sum_prod_type,sgn_sum,prod_mul_distrib]
  rfl

theorem blocks_mass (p : ℝ) (f : G → Cube I → ℝ) :
    mass p (blocks f) = ∏ i, mass p (f i) := by
  unfold mass
  rw [Fintype.prod_sum (fun (i : G) (w : Cube I) => |coeff (f i) w| ^ p)]
  let E : Cube (G × I) ≃ (G → Cube I) := Equiv.curry G I (ZMod 2)
  apply Fintype.sum_equiv E
  intro w
  rw [blocks_coeff,abs_prod]
  let g := fun i => |coeff (f i) (fun j => w (i,j))|
  change (∏ i, g i)^p = ∏ i, (g i)^p
  suffices ∀ s : Finset G, (∏ i ∈ s, g i)^p = ∏ i ∈ s, (g i)^p from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [prod_insert h, prod_insert h, Real.mul_rpow (abs_nonneg _) (prod_nonneg (fun _ _ => abs_nonneg _)), ih]

/-- Beyond three bits per group we retain the general squared-mass bound. -/
def order (I : Type*) [Fintype I] : ℝ := if Fintype.card I = 2 then exponent
  else if Fintype.card I = 3 then eightExponent else 2

theorem order_lo (I : Type*) [Fintype I] : 1 ≤ order I := by
  unfold order; split; exact exponent_lo; split <;> norm_num [eightExponent]

theorem order_hi (I : Type*) [Fintype I] : order I ≤ 2 := by
  unfold order; split; exact exponent_hi; split <;> norm_num [eightExponent]

theorem product_bound (s : G → Finset (Cube I)) :
    mass (order I) (blocks (fun i => ind (s i))) ≤ 1 := by
  rw [blocks_mass]
  refine prod_le_one₀ (fun i _ => sum_nonneg fun w _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  intro i _
  unfold order
  split
  next h => exact local_mass _ (by simp [Cube,h])
  next =>
    split
    next h => exact eight_mass _ (by simp [Cube,h])
    next => exact indicator_mass _ (fun x => by unfold ind; split <;> simp)

end QromOT.BatchOT.Grouped.Walsh
