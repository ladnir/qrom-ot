module

public import QromOT.Grouped.FirstBank

/-! # One common shift hides all programmed first-round addresses -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open Layout
open scoped Classical BigOperators

variable {P : Params} {S : Shape P}

/-- A permutation of the public pads translates every branch's inner address. -/
structure Translation (S : Shape P) where
  move : P.Pad → Equiv.Perm S.D
  view : ∀ n a x, (S.layout.view a (move n x)).1 = (S.layout.view a x).1 + n

def binaryTranslation (P : Params) : Translation (binary P) where
  move n := by
    change Equiv.Perm (ZMod 2 → P.Pad)
    exact Equiv.addRight (fun _ : ZMod 2 => n)
  view _ _ _ := rfl

def fourTranslation {G U : Type} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
    (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Pad U) (eG : G ≃ Fin (Fintype.card G))
    (eC : P.Check ≃ Fin (Fintype.card P.Check)) : Translation (four P idx e eG eC) where
  move n := Equiv.prodCongr (Equiv.addRight (e n)) (Equiv.refl _)
  view n a x := by
    change e.symm (x.1 + e n + line a x.2) = e.symm (x.1 + line a x.2) + n
    rw [add_right_comm,map_add,e.symm_apply_apply]

namespace Translation
variable (D : Translation S) (k : S.First) (z : S.Masks)

def packet (n : P.Pad) : Equiv.Perm S.First :=
  Equiv.piCongrRight fun _ => (Equiv.refl _).prodCongr (D.move n)

def masks (S : Shape P) (n : P.Pad) : Equiv.Perm S.Masks :=
  Equiv.addRight (fun _ => n)

def marks (n : P.Pad) : Set S.Address :=
  Set.range (innerBank (D.packet n k)).cell ∪ Set.range (outerBank (masks S n z)).cell

theorem disjoint : Pairwise (Function.onFun Disjoint (D.marks k z)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  rintro x (⟨⟨i,a⟩,rfl⟩ | ⟨⟨i,a⟩,rfl⟩) (⟨⟨j,b⟩,e⟩ | ⟨⟨j,b⟩,e⟩)
  · simp only [innerBank,Function.Embedding.coeFn_mk,Sigma.mk.injEq,heq_eq_eq,
      Prod.mk.injEq] at e
    obtain ⟨-,rfl,rfl,he⟩ := e
    have eq := (Prod.mk.inj he).2
    change (S.layout.view _ (D.move m (k _).2)).1 = (S.layout.view _ (D.move n (k _).2)).1 at eq
    rw [D.view,D.view] at eq
    exact h (add_left_cancel eq.symm)
  · cases e
  · cases e
  · simp only [outerBank,Function.Embedding.coeFn_mk,Sigma.mk.injEq,heq_eq_eq,
      Prod.mk.injEq] at e
    obtain ⟨-,rfl,rfl,he⟩ := e
    exact h (add_left_cancel (show z _ + n = z _ + m from he.symm))

theorem off (T : S.Table) (K : S.Keys) (n : P.Pad) (x : S.Address)
    (hx : x ∉ D.marks k z n) :
    program (D.packet n k) (masks S n z) T K x = T x :=
  put_other _ _ _ _ (fun j e => hx (Or.inl ⟨j,e⟩)) (fun j e => hx (Or.inr ⟨j,e⟩))

theorem average (f : S.First → S.Masks → ℝ) :
    (𝔼 k, 𝔼 z, f k z) = 𝔼 k, 𝔼 z, 𝔼 n, f (D.packet n k) (masks S n z) := by
  rw [show (𝔼 k, 𝔼 z, 𝔼 n, f (D.packet n k) (masks S n z)) =
      (𝔼 n, 𝔼 k, 𝔼 z, f (D.packet n k) (masks S n z)) by
    rw [Finset.expect_comm (f := fun n k => 𝔼 z, f (D.packet n k) (masks S n z))]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..]
  conv_lhs => rw [← Fintype.expect_const (ι := P.Pad) (𝔼 k, 𝔼 z, f k z)]
  refine Finset.expect_congr rfl fun n _ => Fintype.expect_equiv (D.packet n).symm _ _ ?_
  intro k
  rw [Equiv.apply_symm_apply]
  exact Fintype.expect_equiv (masks S n).symm _ _ fun _ => by simp

end Translation
end QromOT.BatchOT.Grouped.Shape
