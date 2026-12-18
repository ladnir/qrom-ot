module

public import QromOT.Grouped.Slice
public import QromOT.Grouped.Correct

/-! # The exact inner and outer cells prescribed by the first packet -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

variable {P : Params} {S : Shape P}

abbrev Index (S : Shape P) := S.G × S.A
abbrev Masks (S : Shape P) := S.Index → P.Pad
abbrev Keys (S : Shape P) := S.Index → P.Key
abbrev Bank (S : Shape P) := S.Masks × S.Keys

def innerBank (k : S.First) : Slice S.Value S.Index P.Pad where
  cell := ⟨fun j => ⟨.inner,j.1,j.2,S.layout.inner (k j.1) j.2⟩, by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2.1⟩
  code _ := Equiv.refl _

def outerBank (z : S.Masks) : Slice S.Value S.Index P.Key where
  cell := ⟨fun j => ⟨.outer,j.1,j.2,z j⟩, by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2.1⟩
  code _ := Equiv.refl _

variable (k : S.First) (z : S.Masks) (T : S.Table)

def bank : S.Bank := ((innerBank k).read T,(outerBank z).read T)

def put (v : S.Bank) : S.Table :=
  (outerBank z).write ((innerBank k).write T v.1) v.2

theorem put_inner (v : S.Bank) (j : S.Index) :
    put k z T v ((innerBank k).cell j) = v.1 j := by
  unfold put
  rw [Slice.miss _ _ _ (fun _ h => by cases h), Slice.at_cell]
  rfl

theorem put_outer (v : S.Bank) (j : S.Index) :
    put k z T v ((outerBank z).cell j) = v.2 j := by
  unfold put
  rw [Slice.at_cell]
  rfl

theorem put_other (v : S.Bank) {x : S.Address}
    (hi : ∀ j, (innerBank k).cell j ≠ x) (ho : ∀ j, (outerBank z).cell j ≠ x) :
    put k z T v x = T x := by rw [put, Slice.miss _ _ _ ho, Slice.miss _ _ _ hi]

theorem bank_put (v : S.Bank) : bank k z (put k z T v) = v :=
  Prod.ext (funext (put_inner k z T v)) (funext (put_outer k z T v))

theorem put_twice (v w : S.Bank) : put k z (put k z T v) w = put k z T w := by
  funext x
  by_cases i : ∃ j, (innerBank k).cell j = x
  · obtain ⟨j,rfl⟩ := i
    rw [put_inner, put_inner]
  by_cases o : ∃ j, (outerBank z).cell j = x
  · obtain ⟨j,rfl⟩ := o
    rw [put_outer, put_outer]
  simp only [put_other _ _ _ _ (not_exists.mp i) (not_exists.mp o)]

theorem put_bank : put k z T (bank k z T) = T := by
  unfold put bank
  simp only [Slice.restore]

theorem pub_put (v : S.Bank) (r : S.Receiver) :
    pub (put k z T v) r = pub T r := by
  funext i
  unfold pub
  rw [put_other _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)]

def mask (j : S.Index) := (S.layout.view j.2 (k j.1).2).2

def prescribe (K : S.Keys) : S.Bank :=
  (fun j => z j - mask k j, fun j => K j - (k j.1).1)

def program (K : S.Keys) := put k z T (prescribe k z K)

def opened : S.Masks := fun j => mask k j + (innerBank k).read T j

theorem opened_program (K : S.Keys) : opened k (program k z T K) = z := by
  funext j
  change mask k j + (bank k z (put k z T (prescribe k z K))).1 j = z j
  rw [bank_put]
  simp [prescribe]

theorem keys_program (K : S.Keys) (j : S.Index) :
    keys (program k z T K) k j.1 j.2 = K j := by
  change (k j.1).1 + program k z T K ⟨.outer,j.1,j.2,opened k (program k z T K) j⟩ = K j
  rw [opened_program]
  change (k j.1).1 + (bank k z (put k z T (prescribe k z K))).2 j = K j
  rw [bank_put]
  simp [prescribe]

end QromOT.BatchOT.Grouped.Shape
