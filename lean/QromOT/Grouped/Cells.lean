module

public import QromOT.Grouped.Address
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Embedding the two address layers in an arbitrary typed table

The remaining domains of the table are unrestricted. In particular a score
can see shared setup information and all the keys of its group.
-/

@[expose] public section
namespace QromOT.BatchOT.Grouped
open Layout
open scoped Classical BigOperators

/-- The inner and outer cells of one group. The answer decoder for an inner
cell is total so the outer-address map can be given on all table indices. -/
structure Cells (A K P X : Type) (V : X → Type) where
  h : A → K × P → X
  f : A → P → X
  h_inj : Function.Injective (Function.uncurry h)
  f_inj : Function.Injective (Function.uncurry f)
  disjoint : ∀ a p b q, f a p ≠ h b q
  read : ∀ x, V x → P
  read_bij : ∀ a q, Function.Bijective (read (h a q))
  key : ∀ a p, V (f a p) ≃ K

/-- An ordered pair of distinct branches of a common packet. -/
structure Location (A K D : Type) where
  p : Packet K D
  a : A
  b : A
  ne : a ≠ b

namespace Cells

variable {A K P X D : Type} {V : X → Type} (C : Cells A K P X V)
  (ℓ : Layout A D P)

def addr (p : Packet K D) (a : A) : X := C.h a (ℓ.inner p a)

def place (r : Location A K D) : X × X := (C.addr ℓ r.p r.a, C.addr ℓ r.p r.b)

theorem addr_inj {p q : Packet K D} {a b : A} (h : C.addr ℓ p a = C.addr ℓ q b) :
    a = b ∧ ℓ.inner p a = ℓ.inner q b :=
  Prod.mk.inj (C.h_inj (a₁ := (a, ℓ.inner p a)) (a₂ := (b, ℓ.inner q b)) h)

theorem place_inj : Function.Injective (C.place ℓ) := by
  rintro ⟨p,a,b,hab⟩ ⟨q,a',b',_⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨rfl,h₁⟩ := C.addr_inj ℓ h₁
  obtain ⟨rfl,h₂⟩ := C.addr_inj ℓ h₂
  have he : p = q := ℓ.inner_pair hab (Prod.ext h₁ h₂)
  subst q
  rfl

/-- A proof-only decoder, independent of the oracle table. -/
noncomputable def locate (z w : X) : Option (Location A K D) :=
  Function.extend (C.place ℓ) some (fun _ => none) (z,w)

theorem locate_place (r : Location A K D) :
    C.locate ℓ (C.addr ℓ r.p r.a) (C.addr ℓ r.p r.b) = some r :=
  (C.place_inj ℓ).extend_apply _ _ r

theorem locate_eq {z w : X} {r : Location A K D} (h : C.locate ℓ z w = some r) :
    (z,w) = C.place ℓ r := by
  by_cases he : ∃ r, C.place ℓ r = (z,w)
  · obtain ⟨s,hs⟩ := he
    have h' : some s = some r := by
      rw [← C.locate_place ℓ s]
      change C.locate ℓ (C.place ℓ s).1 (C.place ℓ s).2 = _
      rw [hs]
      exact h
    rw [← Option.some.inj h']
    exact hs.symm
  · simp [locate, Function.extend, he] at h

variable [AddCommGroup P] [AddCommGroup K]

def outerCell (r : Location A K D) (v : P) : X := C.f r.a ((ℓ.view r.a r.p.2).2 + v)

noncomputable def next (z w : X) (v : V z) : X :=
  match C.locate ℓ z w with
  | none => z
  | some r => C.outerCell ℓ r (C.read z v)

omit [AddCommGroup K] in
theorem next_place (r : Location A K D) (v : V (C.addr ℓ r.p r.a)) :
    C.next ℓ (C.addr ℓ r.p r.a) (C.addr ℓ r.p r.b) v =
      C.outerCell ℓ r (C.read _ v) := by simp [next, C.locate_place ℓ r]

omit [AddCommGroup K] in
theorem next_injective (r : Location A K D) :
    Function.Injective (C.next ℓ (C.addr ℓ r.p r.a) (C.addr ℓ r.p r.b)) := by
  intro v v' e
  rw [C.next_place ℓ r, C.next_place ℓ r] at e
  have hf := C.f_inj (a₁ := (r.a, (ℓ.view r.a r.p.2).2 + C.read _ v))
    (a₂ := (r.a, (ℓ.view r.a r.p.2).2 + C.read _ v')) e
  exact (C.read_bij _ _).1 (add_left_cancel (Prod.mk.inj hf).2)

def zPad (T : ∀ x, V x) (p : Packet K D) (a : A) : P :=
  (ℓ.view a p.2).2 + C.read _ (T (C.addr ℓ p a))

def keys (T : ∀ x, V x) (p : Packet K D) (a : A) : K :=
  p.1 + C.key a (C.zPad ℓ T p a) (T _)

variable [DecidableEq X] [DecidableEq A]

/-- Refreshing the outer cell changes exactly one key. This is valid even
when the sibling relevant to the encryption is outside the address pair. -/
theorem keys_update (T : ∀ x, V x) (p : Packet K D) (a : A)
    (v : V (C.f a (C.zPad ℓ T p a))) :
    C.keys ℓ (Function.update T (C.f a (C.zPad ℓ T p a)) v) p =
      Function.update (C.keys ℓ T p) a (p.1 + C.key a _ v) := by
  let z := C.zPad ℓ T p a
  have hz (b : A) : C.zPad ℓ (Function.update T (C.f a z) v) p b = C.zPad ℓ T p b := by
    unfold zPad addr
    rw [Function.update_of_ne (C.disjoint a z b _).symm]
  funext b
  change C.keys ℓ (Function.update T (C.f a z) v) p b = _
  unfold keys
  rw [hz]
  by_cases he : b = a
  · subst b; simp [z]
  · have hne : C.f b (C.zPad ℓ T p b) ≠ C.f a z :=
      fun h => he (Prod.mk.inj (C.f_inj (a₁ := (b,C.zPad ℓ T p b)) (a₂ := (a,z)) h)).1
    rw [Function.update_of_ne hne, Function.update_of_ne he]

end Cells
end QromOT.BatchOT.Grouped
