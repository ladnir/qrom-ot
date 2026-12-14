import QromOT.Security.FiatShamir.FSSeededOracles
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

/-! Fixed-width coordinates for exact binary polynomial hashes. -/

namespace QromOT.BatchOT.CertifiedHash
open Cslib

/-- Prefix projection is a balanced additive map on binary coordinates. -/
def prefixBits {b w : ℕ} (hb : b ≤ w) : BitString w →+ BitString b where
  toFun v j := v (Fin.castLE hb j)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem prefixBits_surjective {b w : ℕ} (hb : b ≤ w) :
    Function.Surjective (prefixBits hb) := by
  intro v
  refine ⟨fun j => if h : j.val < b then v ⟨j.val, h⟩ else false, ?_⟩
  funext j
  change (if h : j.val < b then v ⟨j.val, h⟩ else false) = v j
  simp only [dite_eq_left j.isLt]

/-- Pair addresses by concatenating their fixed-width coordinates. -/
def pairWord {X Y : Type} {a b : ℕ} (x : X ↪ BitString a) (y : Y ↪ BitString b) :
    X × Y ↪ BitString (a + b) where
  toFun p := Fin.append (x p.1) (y p.2)
  inj' := by
    intro p q h
    apply Prod.ext
    · apply x.injective
      funext i
      simpa using congrFun h (Fin.castAdd b i)
    · apply y.injective
      funext i
      simpa using congrFun h (Fin.natAdd a i)

/-- One binary field with explicit address and output coordinates. -/
noncomputable def binary {X Y : Type} {a b w : ℕ} (hw : w ≠ 0) (ha : a ≤ w)
    (hb : b ≤ w) (x : X ↪ BitString a) (y : BitString b ≃ Y) :
    FS.Seeded.PolyHash X Y where
  ι := Unit
  F := fun _ => BinaryField w
  G := fun _ => BitString b
  enc := fun _ => x.trans (BinaryField.embed hw ha)
  out := fun _ => (prefixBits hb).comp (BinaryField.equivBits hw).toAddMonoidHom
  onto := fun _ => (prefixBits_surjective hb).comp (BinaryField.equivBits hw).surjective
  digest :=
    { toFun := fun v => y (v ())
      invFun := fun v _ => y.symm v
      left_inv := fun v => funext fun i => by cases i; exact y.symm_apply_apply (v ())
      right_inv := y.apply_symm_apply }

end QromOT.BatchOT.CertifiedHash
