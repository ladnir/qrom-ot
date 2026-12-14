module

public import Mathlib.Logic.Equiv.Defs
public import Init.Data.BitVec.Lemmas

/-!
# A public hash query on computational basis states

Fix the function `H` shared by the protocol and an external reference.
The XOR query permutes basis labels. A quantum model can extend this
permutation linearly. The lemmas here only concern its action on labels.
-/

public section

namespace EchoOT.GlobalOracle

variable {X : Type u} {w : Nat}

/-- The oracle call leaves the address intact and XORs the hash into the target. -/
@[expose] def query (H : X → BitVec w) (input : X × BitVec w) : X × BitVec w :=
  (input.1, input.2 ^^^ H input.1)

theorem query_involutive (H : X → BitVec w) : Function.Involutive (query H) := by
  rintro ⟨x, y⟩
  simp [query, BitVec.xor_assoc]

@[expose] def basisPermutation (H : X → BitVec w) : Equiv.Perm (X × BitVec w) where
  toFun := query H
  invFun := query H
  left_inv := query_involutive H
  right_inv := query_involutive H

theorem basisPermutation_apply (H : X → BitVec w) (x : X) (y : BitVec w) :
    basisPermutation H (x, y) = (x, y ^^^ H x) := by
  unfold basisPermutation query
  rfl

@[simp] theorem reference_read (H : X → BitVec w) (x : X) :
    basisPermutation H (x, 0#w) = (x, H x) :=
  congrArg (fun y : BitVec w => (x, y)) (BitVec.zero_xor (x := H x))

/-- A private table gives the public answer at an address exactly when
its entry agrees there, for every initial target value. -/
theorem query_eq_iff (H privateTable : X → BitVec w) (x : X) (y : BitVec w) :
    basisPermutation privateTable (x, y) = basisPermutation H (x, y) ↔
      privateTable x = H x := by
  change (x, y ^^^ privateTable x) = (x, y ^^^ H x) ↔ _
  simp

/-- The party derives the Fiat–Shamir challenge from the public digest at
the encoded statement, commitments and nonce. The decoding rule determines
the challenge type, e.g. a vector of trits. -/
@[expose] def challenge {C : Type v} (H : X → BitVec w) (decode : BitVec w → C) (point : X) : C :=
  decode (H point)

/-- The reference checks the chosen challenges through its public oracle
port. This tests the hash component of a transcript. -/
def hashCheck {C : Type v} [DecidableEq C] (H : X → BitVec w) (decode : BitVec w → C)
    (point : X) (chosen : C) : Bool :=
  decide (decode (basisPermutation H (point, 0#w)).2 = chosen)

theorem hashCheck_eq_true_iff {C : Type v} [DecidableEq C] (H : X → BitVec w)
    (decode : BitVec w → C) (point : X) (chosen : C) :
    hashCheck H decode point chosen = true ↔ challenge H decode point = chosen := by
  unfold hashCheck
  rw [reference_read]
  exact decide_eq_true_iff

theorem reference_rejects_private_challenge {C : Type v} [DecidableEq C]
    (H privateTable : X → BitVec w) (decode : BitVec w → C) (point : X)
    (different : challenge H decode point ≠ challenge privateTable decode point) :
    hashCheck H decode point (challenge privateTable decode point) = false := by
  unfold hashCheck
  rw [reference_read]
  exact decide_eq_false different

end EchoOT.GlobalOracle
