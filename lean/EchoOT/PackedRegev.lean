module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Packed Regev encryption

Each ciphertext column uses one binary coin vector and one packed message symbol.
The last symbol is padded with high zero bits.
-/

public section

namespace EchoOT.PackedRegev

open scoped BigOperators

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Key (F : Type) (N : ℕ) := Fin N → F
abbrev CoinMatrix (N c : ℕ) := Fin N → Fin c → Bool
abbrev Cipher (F : Type) (n c : ℕ) := (Fin n → Fin c → F) × (Fin c → F)
abbrev Columns (m g : ℕ) := (m + g - 1) / g

theorem columns_eq_ceilDiv (m g : ℕ) : Columns m g = m ⌈/⌉ g := rfl

variable {F : Type} [Field F] {N n m : ℕ}

/-- The matrix coefficient on the wire for a public prime modulus q. -/
@[expose] def scale (q g : ℕ) : ZMod q := ((q / 2 ^ g : ℕ) : ZMod q)

@[expose] def bit (b : Bool) : F := if b then 1 else 0

/-- Field-valued packing extends linearly to nonbinary vectors. A bit position beyond the
message length contributes zero. -/
@[expose] def pack (g : ℕ) (x : Fin m → F) (a : ℕ) : F :=
  ∑ j : Fin g, if h : a * g + j.val < m then (2 : F) ^ j.val * x ⟨_, h⟩ else 0

theorem pack_add (x y : Fin m → F) (g a : ℕ) :
    pack g (x + y) a = pack g x a + pack g y a := by
  unfold pack
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all [mul_add]

theorem pack_zero (g a : ℕ) : pack (m := m) g (0 : Fin m → F) a = 0 := by
  simp [pack]

/-- Both ciphertext components for a single key p and binary matrix Y. -/
@[expose] def encrypt (A : Fin N → Fin n → F) (D : F) (p : Key F N) (g : ℕ)
    (r : Bits m) (Y : CoinMatrix N (Columns m g)) : Cipher F n (Columns m g) :=
  (fun j a => ∑ i, A i j * bit (Y i a),
   fun a => (∑ i, p i * bit (Y i a)) + D * pack g (fun j => bit (r j)) a.val)

end EchoOT.PackedRegev
