module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases

/-!
# Small facts shared by the port

Facts about `Fin 2` and `ZMod 2`, and three facts about finite averages, that several files of the
port had each proved as private copies. Each is stated once here, in the namespace
`EchoOT.BatchOTq`, so that every file of the port finds it unqualified.

## Main results

* `fin_two_cases`, `fin_one_eq_zero`: the two parties.
* `zmod2_add_add`, `zmod2_eq_or`, `zmod2_succ_ne`, `prod_zmod2_ite`: `ZMod 2` arithmetic.
* `expect_prod`, `expect_le_of_forall_le`, `sq_expect_le`: an average over a product, a bound on
  an average, and Jensen for the square.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open Finset
open scoped BigOperators

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

theorem fin_one_eq_zero : ((1 : Fin 2) = 0) = False := by decide

theorem zmod2_add_add (a b : ZMod 2) : a + (a + b) = b := by
  revert a b; decide

theorem zmod2_eq_or : ∀ v w : ZMod 2, v = w ∨ v = w + 1 := by decide

theorem zmod2_succ_ne : ∀ w : ZMod 2, w + 1 ≠ w := by decide

/-- A product over `ZMod 2` of a two-valued function. -/
theorem prod_zmod2_ite {M : Type} [CommMonoid M] (c : ZMod 2) (X Y : M) :
    ∏ a : ZMod 2, (if a = c then X else Y) = X * Y := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
    Finset.prod_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have : c = 0 ∨ c = 1 := by revert c; decide
  rcases this with rfl | rfl
  · simp
  · rw [ite_eq_right (by decide), ite_eq_left rfl, mul_comm]

section Averages

variable {ι : Type} [Fintype ι]

/-- An average over a product is two nested averages. -/
theorem expect_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    𝔼 p, f p = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← Finset.univ_product_univ]
  exact Finset.expect_product' Finset.univ Finset.univ fun x y => f (x, y)

/-- An average of values at most `a ≥ 0` is at most `a`. -/
theorem expect_le_of_forall_le {f : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, f x ≤ a) :
    𝔼 x, f x ≤ a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty, ha]
  · exact Finset.expect_le Finset.univ_nonempty fun x _ => h x

/-- Jensen for the square: `(𝔼 f)² ≤ 𝔼 f²`. -/
theorem sq_expect_le (f : ι → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty]
  · have := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
    simpa using this

end Averages

end EchoOT.BatchOTq
