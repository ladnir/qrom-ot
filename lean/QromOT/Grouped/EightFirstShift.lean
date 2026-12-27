import QromOT.Grouped.EightKeyLaw

/-! # Translating every inner and outer key address by one common pad -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Translation
open scoped Classical BigOperators
variable {S : Suite}

def move (n : Pad) := Equiv.prodCongr (Equiv.addRight n) (Equiv.refl Pad)

theorem view (n : Pad) (a : Digit) (x : Pad × Pad) :
    (layout.view a (move n x)).1 = (layout.view a x).1 + n :=
  add_right_comm x.1 n (line a x.2)

variable (k : S.KeysMsg) (z : S.Masks)

def packet (n : Pad) : Equiv.Perm S.KeysMsg :=
  Equiv.piCongrRight fun _ => (Equiv.refl _).prodCongr (move n)

def masks (S : Suite) (n : Pad) : Equiv.Perm S.Masks :=
  Equiv.addRight (fun _ => n)

def marks (n : Pad) : Set S.Address :=
  Set.range (innerBank (packet n k)).cell ∪ Set.range (outerBank (masks S n z)).cell

theorem disjoint : Pairwise (Function.onFun Disjoint (marks k z)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  rintro x (⟨⟨i,a⟩,rfl⟩ | ⟨⟨i,a⟩,rfl⟩) (⟨⟨j,b⟩,e⟩ | ⟨⟨j,b⟩,e⟩)
  · have e' : (j,b,layout.inner (packet m k j) b) = (i,a,layout.inner (packet n k i) a) :=
      eq_of_heq (Sigma.mk.inj e).2
    obtain ⟨rfl,e''⟩ := Prod.mk.inj e'
    obtain ⟨rfl,he⟩ := Prod.mk.inj e''
    have eq := (Prod.mk.inj he).2
    change (layout.view _ (move m (k _).2)).1 = (layout.view _ (move n (k _).2)).1 at eq
    rw [view,view] at eq
    exact h (add_left_cancel eq.symm)
  · cases e
  · cases e
  · have e' : (j,b,masks S m z (j,b)) = (i,a,masks S n z (i,a)) :=
      eq_of_heq (Sigma.mk.inj e).2
    obtain ⟨rfl,e''⟩ := Prod.mk.inj e'
    obtain ⟨rfl,he⟩ := Prod.mk.inj e''
    exact h (add_left_cancel (show z _ + n = z _ + m from he.symm))

theorem off (T : S.Book) (K : S.CellKeys) (n : Pad) (x : S.Address)
    (hx : x ∉ marks k z n) :
    program (packet n k) (masks S n z) T K x = T x :=
  put_other _ _ _ _ (fun j e => hx (Or.inl ⟨j,e⟩)) (fun j e => hx (Or.inr ⟨j,e⟩))

theorem average (f : S.KeysMsg → S.Masks → ℝ) :
    (𝔼 k, 𝔼 z, f k z) = 𝔼 k, 𝔼 z, 𝔼 n, f (packet n k) (masks S n z) := by
  rw [show (𝔼 k, 𝔼 z, 𝔼 n, f (packet n k) (masks S n z)) =
      (𝔼 n, 𝔼 k, 𝔼 z, f (packet n k) (masks S n z)) by
    rw [Finset.expect_comm (f := fun n k => 𝔼 z, f (packet n k) (masks S n z))]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..]
  conv_lhs => rw [← Fintype.expect_const (ι := Pad) (𝔼 k, 𝔼 z, f k z)]
  refine Finset.expect_congr rfl fun n _ => Fintype.expect_equiv (packet n).symm _ _ ?_
  intro k
  rw [Equiv.apply_symm_apply]
  exact Fintype.expect_equiv (masks S n).symm _ _ fun _ => by simp

end QromOT.BatchOT.Grouped.Eight.Suite.Translation
