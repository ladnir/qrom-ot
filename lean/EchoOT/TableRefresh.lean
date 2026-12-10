module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi

/-!
# Replacing one entry of a finite random oracle

At a recorded address, the oracle's answer and an independent uniform challenge can be
exchanged without changing their joint distribution with the rest of the oracle.
-/

public section

namespace EchoOT.TableRefresh

open scoped BigOperators

variable {A V M : Type*} [DecidableEq A]

/-- Exchange the table entry at `x` with a spare value, retaining the old entry. -/
@[expose] def swapEntry (x : A) : ((A → V) × V) ≃ ((A → V) × V) where
  toFun p := (Function.update p.1 x p.2, p.1 x)
  invFun p := (Function.update p.1 x p.2, p.1 x)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype A] [Fintype V] [AddCommMonoid M] [Module ℚ≥0 M]

/-- The old and updated tables are exchangeable when the original table and the spare
value are independent and uniform. The score may inspect every entry of both tables. -/
theorem expect_swap_tables (x : A) (F : (A → V) → (A → V) → M) :
    (𝔼 p : (A → V) × V, F p.1 (Function.update p.1 x p.2)) =
      𝔼 p : (A → V) × V, F (Function.update p.1 x p.2) p.1 := by
  apply Fintype.expect_equiv (swapEntry x) _ _
  rintro ⟨H, v⟩
  simp [swapEntry]

/-- On one recorded branch, the prefix may depend on any entry other than `x`.
Publishing the oracle answer and retaining the table gives the same expected score as
publishing a uniform challenge and installing it at `x` for the continuation. -/
theorem mean_read_eq_refresh (x : A) (score : (A → V) → (A → V) → V → M)
    (stable : ∀ H v post y, score (Function.update H x v) post y = score H post y) :
    (𝔼 p : (A → V) × V, score p.1 p.1 (p.1 x)) =
      𝔼 p : (A → V) × V, score p.1 (Function.update p.1 x p.2) p.2 := by
  apply Fintype.expect_equiv (swapEntry x) _ _
  rintro ⟨H, v⟩
  simp [swapEntry, stable]

end EchoOT.TableRefresh
