module

public import QromOT.Algebra.Sender.Games

/-!
# Step 3 of the corrupt-sender proof: the relabelling lemmas

The key switch uses a change of variables for each branch of each row.
-/

@[expose] public section

namespace QromOT.BatchOT.CorruptSender.Proofs

open Finset
open scoped BigOperators

/-! ### The two branches of a row -/

theorem zmod2_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by
  revert x; decide

theorem zmod2_eq_add_one {x y : ZMod 2} (h : y ≠ x) : y = x + 1 := by
  revert x y; decide

theorem zmod2_prod {M : Type} [CommMonoid M] (g : ZMod 2 → M) (x : ZMod 2) :
    ∏ a, g a = g x * g (x + 1) := by
  have h : (univ : Finset (ZMod 2)) = {x, x + 1} := by revert x; decide
  rw [h, Finset.prod_pair (zmod2_add_one_ne x).symm]

/-- Coins indexed by row and branch, as the coins of the branch `bᵢ` and of the branch
`bᵢ + 1`. -/
def branchEquiv {ι X : Type} (b : ι → ZMod 2) : (ι × ZMod 2 → X) ≃ (ι → X) × (ι → X) where
  toFun k := (fun i => k (i, b i), fun i => k (i, b i + 1))
  invFun p := fun ia => if ia.2 = b ia.1 then p.1 ia.1 else p.2 ia.1
  left_inv k := by
    funext ⟨i, a⟩
    by_cases h : a = b i
    · subst h; simp
    · simp only [h, ↓reduceIte]
      rw [← zmod2_eq_add_one h]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp
    · simp

/-! ### Overwriting the row setup -/

variable {P : Params}

theorem withSetup_setup (T : P.Table) (Arow : P.Row → P.RowPub) :
    (withSetup T Arow).setup = Arow := rfl

theorem withSetup_withSetup_setup (T : P.Table) (Arow : P.Row → P.RowPub) :
    withSetup (withSetup T Arow) T.setup = T := by
  funext ⟨d, x⟩
  cases d <;> rfl

/-- `(A, T) ↦ (setup of T, T with setup A)`, an involution. -/
def setupSwap : (P.Row → P.RowPub) × P.Table ≃ (P.Row → P.RowPub) × P.Table where
  toFun p := (p.2.setup, withSetup p.2 p.1)
  invFun p := (p.2.setup, withSetup p.2 p.1)
  left_inv p := Prod.ext (withSetup_setup p.2 p.1) (withSetup_withSetup_setup p.2 p.1)
  right_inv p := Prod.ext (withSetup_setup p.2 p.1) (withSetup_withSetup_setup p.2 p.1)

end QromOT.BatchOT.CorruptSender.Proofs
