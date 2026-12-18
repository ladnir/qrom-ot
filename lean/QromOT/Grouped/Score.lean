module

public import QromOT.Grouped.Cells
public import Mathlib.Basic.Real.Basic

/-! # Resampling one outer key in a multibranch table -/

@[expose] public section

namespace QromOT.BatchOT.Grouped.Cells

open Layout
open scoped BigOperators

variable {A K P X D : Type} {V : X → Type} (C : Cells A K P X V)
  (ℓ : Layout A D P) [AddCommGroup P] [AddCommGroup K]

/-- A score on one branch can depend on the complete vector of keys and
on public setup data read from other domains of the same table. -/
abbrev Score (A K : Type) {X : Type} (V : X → Type) :=
  (∀ x, V x) → (A → K) → A → ℝ

variable (s : Score A K V)

noncomputable def pairScore (z w : X) (T : ∀ x, V x) : ℝ :=
  match C.locate ℓ z w with
  | none => 0
  | some r => s T (C.keys ℓ T r.p) r.a

theorem score_place (r : Location A K D) (T : ∀ x, V x) :
    C.pairScore ℓ s (C.addr ℓ r.p r.a) (C.addr ℓ r.p r.b) T =
      s T (C.keys ℓ T r.p) r.a := by
  simp [pairScore, C.locate_place ℓ r]

variable [DecidableEq A] [DecidableEq X] [Fintype K] [∀ x, Fintype (V x)]

/-- A fresh key has a small average score even when all other keys are
fixed. Changing the outer cells directly does not change the score function. -/
structure Fresh (ε : ℝ) : Prop where
  nonneg : ∀ T k a, 0 ≤ s T k a
  le_one : ∀ T k a, s T k a ≤ 1
  side : ∀ T a p (v : V (C.f a p)), s (Function.update T (C.f a p) v) = s T
  mean : ∀ T k a, 𝔼 v : K, s T (Function.update k a v) a ≤ ε

variable {s} {ε : ℝ}

theorem resample (h : C.Fresh s ε) (r : Location A K D) (T : ∀ x, V x) :
    let z := C.addr ℓ r.p r.a
    let w := C.addr ℓ r.p r.b
    let o := C.next ℓ z w (T z)
    (Fintype.card (V o) : ℝ)⁻¹ *
      ∑ v : V o, C.pairScore ℓ s z w (Function.update T o v) ≤ ε := by
  dsimp only
  rw [C.next_place ℓ r]
  let u := C.zPad ℓ T r.p r.a
  let f := C.f r.a u
  let e : V f ≃ K := (C.key r.a u).trans (Equiv.addLeft r.p.1)
  have hsum :
      ∑ v : V f, C.pairScore ℓ s (C.addr ℓ r.p r.a) (C.addr ℓ r.p r.b)
        (Function.update T f v) =
      ∑ k : K, s T (Function.update (C.keys ℓ T r.p) r.a k) r.a := by
    refine Fintype.sum_equiv e _ _ fun v => ?_
    rw [C.score_place ℓ s r, C.keys_update ℓ T r.p r.a v, h.side T r.a u v]
    rfl
  change (Fintype.card (V f) : ℝ)⁻¹ *
    ∑ v : V f, C.pairScore ℓ s (C.addr ℓ r.p r.a) (C.addr ℓ r.p r.b)
      (Function.update T f v) ≤ ε
  rw [Fintype.card_congr e, hsum, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card]
  exact h.mean _ _ _

end QromOT.BatchOT.Grouped.Cells
