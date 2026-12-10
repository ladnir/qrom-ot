module

public import EchoOT.BatchOTq.Oracle.OutSlice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Log

/-!
# The bit layout of the random oracle's coherent ports

A coherent query is the XOR oracle gate `|x, y⟩ ↦ |x, y ⊕ f x⟩` of a function
`f : {0,1}^a → {0,1}^b` (`Cslib.Quantum.xorGate`). The tables of the random oracle are typed, so
they are put in this form by a bit layout:

* every finite type `α` has a binary code `code α : α ↪ {0,1}^(bits α)`, through
  `Fintype.equivFin`, and a decoder `decode α`, its partial inverse;
* a `BitVec w` is a string `Fin w → Bool` (`bitVecEquiv`);
* the main table `T` is queried through `mainFun P T`: decode the query to an address, then read
  the injective encoding `P.gate T` of its value; the strings that code no address answer `0`.
  The packet hash `Hb` is queried through `bindFun P Hb` in the same way.

The width of the codes does not enter any bound. What does is that tables agreeing off a set `D` of
addresses give functions agreeing off `code '' D` (`mainFun_eq_of_not_mem`), and that the codes of
the output-salt slices are pairwise disjoint (`code_outSlice_disjoint`).
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT

/-! ### Binary codes of finite types -/

/-- Strings of `n` bits, as the numbers below `2 ^ n`. -/
def bitsEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

section Code

variable (α : Type) [Fintype α]

/-- The width of the binary code of `α`: `⌈log₂ |α|⌉`. -/
def bits : ℕ := Nat.clog 2 (Fintype.card α)

theorem card_le_two_pow_bits : Fintype.card α ≤ 2 ^ bits α :=
  Nat.le_pow_clog (by norm_num) _

/-- The binary code of a finite type: the index of an element under `Fintype.equivFin`, written in
`bits α` bits. -/
noncomputable def code : α ↪ (Fin (bits α) → Bool) :=
  ((Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb (card_le_two_pow_bits α))).trans
    (bitsEquivFin (bits α)).symm.toEmbedding

/-- The decoder: the element a string codes, if any. -/
noncomputable def decode : (Fin (bits α) → Bool) → Option α :=
  Function.partialInv (code α)

variable {α}

@[simp] theorem decode_code (a : α) : decode α (code α a) = some a :=
  Function.partialInv_left (code α).injective a

theorem code_of_decode_eq_some {x : Fin (bits α) → Bool} {a : α} (h : decode α x = some a) :
    code α a = x :=
  ((code α).injective.isPartialInv a x).1 h

end Code

/-- A bit vector as a string of bits. -/
def bitVecEquiv (w : ℕ) : BitVec w ≃ (Fin w → Bool) :=
  BitVec.equivFin.toEquiv.trans (bitsEquivFin w).symm

/-! ### The functions queried by the coherent ports -/

variable (P : Params)

/-- The main table as a function on strings: decode the query to an address and read the encoding
of its value; strings that code no address answer `0`. -/
noncomputable def mainFun (T : P.Table) : (Fin (bits P.Addr) → Bool) → (Fin P.w → Bool) :=
  fun x => match decode P.Addr x with
    | some a => bitVecEquiv P.w (P.gate T a)
    | none => fun _ => false

/-- The packet hash as a function on strings, in the same way. -/
noncomputable def bindFun (Hb : P.BindTable) : (Fin (bits P.Packet) → Bool) → (Fin P.wb → Bool) :=
  fun x => match decode P.Packet x with
    | some p => bitVecEquiv P.wb (Hb p)
    | none => fun _ => false

variable {P}

/-- **Tables that agree off `D` give functions that agree off the codes of `D`.** -/
theorem mainFun_eq_of_not_mem {T T' : P.Table} {D : Set P.Addr} (h : ∀ a ∉ D, T' a = T a)
    (x : Fin (bits P.Addr) → Bool) (hx : x ∉ code P.Addr '' D) : mainFun P T' x = mainFun P T x :=
        by
  unfold mainFun
  rcases hd : decode P.Addr x with _ | a
  · rfl
  · have ha : a ∉ D := fun ha => hx ⟨a, ha, code_of_decode_eq_some hd⟩
    simp only [Params.gate, h a ha]

/-- The codes of the output-salt slices are pairwise disjoint. -/
theorem code_outSlice_disjoint :
    Pairwise (Function.onFun Disjoint fun ζ : P.OutSalt => code P.Addr '' ↑(outSlice P ζ)) :=
  fun _ _ h => (Set.disjoint_image_iff (code P.Addr).injective).mpr
    (Finset.disjoint_coe.mpr (outSlice_disjoint h))

/-- **Overwriting the slice of `ζ`** changes the main function only on the codes of the slice. -/
theorem mainFun_piecewise_eq (ζ : P.OutSalt) (U T : P.Table) (x : Fin (bits P.Addr) → Bool)
    (hx : x ∉ code P.Addr '' ↑(outSlice P ζ)) :
    mainFun P ((outSlice P ζ).piecewise U T) x = mainFun P T x :=
  mainFun_eq_of_not_mem (fun _ ha => Finset.piecewise_eq_of_notMem _ _ _ ha) x hx

end EchoOT.BatchOTq
