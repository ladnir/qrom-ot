module

public import QromOT.Grouped.Address
public import QromOT.Protocol.Honest
public import Mathlib.Tactic.FinCases

/-!
# Grouping the binary check coordinates

A group has one matrix and one public shift. The two-tail cipher of the
binary protocol is unchanged. The four-way scheme uses it twice and sends
one masked label vector per branch.
-/

@[expose] public section
namespace QromOT.BatchOT.Grouped

/-- Each tail carries one plaintext. In the direct encoding the plaintext
is the entire label. In the masked encoding it is a seed for the pad oracle. -/
structure Codec (L I : Type) where
  Random : Type
  Extra : Type
  [randomFinite : Fintype Random]
  [extraFinite : Fintype Extra]
  [extraDec : DecidableEq Extra]
  pack : (L → I → L) → Random → (I → L) → L × Extra
  unpack : (L → I → L) → L → Extra → I → L
  correct : ∀ J s m, unpack J (pack J s m).1 (pack J s m).2 = m

attribute [instance] Codec.randomFinite Codec.extraFinite Codec.extraDec

def Codec.direct (L : Type) : Codec L Unit where
  Random := Unit
  Extra := Unit
  pack _ _ m := (m (), ())
  unpack _ v _ _ := v
  correct _ _ _ := by ext ⟨⟩; rfl

def Codec.masked (L I : Type) [AddCommGroup L] [Module (ZMod 2) L]
    [DecidableEq L] [Fintype L] [DecidableEq I] [Fintype I] : Codec L I where
  Random := L
  Extra := I → L
  pack J s m := (s, m + J s)
  unpack J s w := w + J s
  correct _ _ _ := by simp [add_assoc, add_self_eq_zero_of_zmod2]

/-- G indexes independent groups, I the bit positions in a group, A the
branches, H the ciphertext heads, and D the public address data. -/
structure Shape (P : Params) where
  G : Type
  I : Type
  A : Type
  H : Type
  D : Type
  [groupFinite : Fintype G]
  [groupDec : DecidableEq G]
  [indexFinite : Fintype I]
  [indexDec : DecidableEq I]
  [branchFinite : Fintype A]
  [branchDec : DecidableEq A]
  [headFinite : Fintype H]
  [headDec : DecidableEq H]
  [dataFinite : Fintype D]
  [dataDec : DecidableEq D]
  coord : G × I ≃ P.Row
  bits : A ≃ (I → ZMod 2)
  tail : A ≃ H × ZMod 2
  layout : Layout A D P.Pad
  codec : Codec P.L I
  /-- The fixed enumerations in which the read programs (`Reads.gather`), the bank writes
  and the extractor visit groups, branches, bit positions and checks. -/
  enumG : G ≃ Fin (Fintype.card G)
  enumA : A ≃ Fin (Fintype.card A)
  enumI : I ≃ Fin (Fintype.card I)
  enumCheck : P.Check ≃ Fin (Fintype.card P.Check)

attribute [instance] Shape.groupFinite Shape.groupDec Shape.indexFinite Shape.indexDec
  Shape.branchFinite Shape.branchDec Shape.headFinite Shape.headDec Shape.dataFinite Shape.dataDec

/-- The enumeration of a product, first component major (`finProdFinEquiv`). -/
def enumProd {α β : Type} {m n : ℕ} (e : α ≃ Fin m) (e' : β ≃ Fin n) : α × β ≃ Fin (m * n) :=
  (e.prodCongr e').trans finProdFinEquiv

/-- The enumeration of the four branches of a two-bit group: `a ↦ a 0 + 2 a 1`. -/
def digitEnum : Layout.Digit ≃ Fin (Fintype.card Layout.Digit) :=
  (finFunctionFinEquiv : (Fin 2 → Fin 2) ≃ Fin (2 ^ 2)).trans (finCongr (by decide))

namespace Shape

/-- The extraction candidates `(group, branch, position)` in a fixed order. -/
def cands {P : Params} (S : Shape P) :
    S.G × S.A × S.I ≃ Fin (Fintype.card S.G * (Fintype.card S.A * Fintype.card S.I)) :=
  enumProd S.enumG (enumProd S.enumA S.enumI)

/-- The binary shape. Its check enumeration is `Fintype.equivFin` (no efficiency claim is made
for this instance). -/
noncomputable def binary (P : Params) : Shape P where
  G := P.Row
  I := Unit
  A := ZMod 2
  H := Unit
  D := ZMod 2 → P.Pad
  coord := Equiv.prodPUnit _
  bits := ⟨fun a _ => a, fun v => v (), fun _ => rfl, fun _ => by ext ⟨⟩; rfl⟩
  tail := (Equiv.punitProd _).symm
  layout := Layout.binary _
  codec := Codec.direct _
  enumG := P.rowEnum
  enumA := finCongr (ZMod.card 2).symm
  enumI := (Equiv.ofUnique Unit (Fin 1)).trans (finCongr Fintype.card_unit.symm)
  enumCheck := Fintype.equivFin _

open Layout

/-- Transport the polynomial-basis representation to the existing pad type. -/
def fourLayout {U P : Type} (e : P ≃ Pad U) : Layout Digit (Pad U × Pad U) P where
  view a := ((Layout.four U).view a).trans (Equiv.prodCongr e.symm e.symm)
  pair := by
    intro a b hab x y h
    apply (Layout.four U).pair hab
    exact Prod.ext (e.symm.injective (Prod.mk.inj h).1) (e.symm.injective (Prod.mk.inj h).2)

/-- The four-way shape. The groups and the checks are visited in the order of `enumG` and
`enumCheck`, the branches in the order of `digitEnum`. -/
def four (P : Params) {G U : Type} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
    (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Pad U) (enumG : G ≃ Fin (Fintype.card G))
    (enumCheck : P.Check ≃ Fin (Fintype.card P.Check)) : Shape P where
  G := G
  I := Fin 2
  A := Digit
  H := ZMod 2
  D := Pad U × Pad U
  coord := idx
  bits := Equiv.refl _
  tail := ⟨fun a => (a 0, a 1), fun p => ![p.1, p.2],
    fun a => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  layout := fourLayout e.toEquiv
  codec := Codec.masked _ _
  enumG := enumG
  enumA := digitEnum
  enumI := finCongr (Fintype.card_fin 2).symm
  enumCheck := enumCheck

end Shape
end QromOT.BatchOT.Grouped
