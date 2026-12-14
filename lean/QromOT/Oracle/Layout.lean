module

public import QromOT.Oracle.OutSlice
public import QromOT.Efficiency.Cost.BitCode
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FinCases

/-!
# The bit layout of the random oracle's coherent ports

A coherent query is the XOR oracle gate `|x, y⟩ ↦ |x, y ⊕ f x⟩` of a function
`f : {0,1}^a → {0,1}^b` (`Cslib.Quantum.xorGate`). The tables of the random oracle are typed, so
they are put in this form by a bit layout:

* every port type `α` has a structured binary code `code α : α ↪ {0,1}^(bits α)` and a decoder
  `decode α` (class `PortCode`). There are exactly five port types, each with one instance:
  addresses `P.Addr` (a tagged sum over the domains, each domain's input the product of its
  components' codes), packets `P.Packet` (a product, the row ciphertexts in the order of
  `P.rowEnum`), first messages `P.Flight1` (per row in the order of `P.rowEnum`), digest pairs
  `BitVec n × BitVec n` (the bits of the two vectors) and check seeds `P.Seed` (`P.seedCode`).
  The component codes are fields of `Params`. There is no fallback instance, so `code` at any
  other type does not elaborate;
* the old code of every finite type by its index under `Fintype.equivFin` is kept as
  `rankCode α : α ↪ {0,1}^(rankBits α)`, with decoder `rankDecode α`, for state codes; no port
  uses it;
* a `BitVec w` is a string `Fin w → Bool` (`bitVecEquiv`);
* the main table `T` is queried through `mainFun P T`: decode the query to an address, then read
  the injective encoding `P.gate T` of its value; the strings that code no address answer `0`.
  The packet hash `Hb` is queried through `bindFun P Hb` in the same way.

The width of the codes does not enter any bound. What does is that tables agreeing off a set `D` of
addresses give functions agreeing off `code '' D` (`mainFun_eq_of_not_mem`), and that the codes of
the output-salt slices are pairwise disjoint (`code_outSlice_disjoint`).
-/

@[expose] public section

namespace QromOT.BatchOTq

open QromOT.BatchOT
open Cslib.Crypto.Protocols.UC.Quantum (BitCode)

/-! ### Binary codes of finite types -/

/-- Strings of `n` bits, as the numbers below `2 ^ n`. -/
def bitsEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-! ### Rank codes (state codes only) -/

section Rank

variable (α : Type) [Fintype α]

/-- The width of the rank code of `α`: `⌈log₂ |α|⌉`. -/
def rankBits : ℕ := Nat.clog 2 (Fintype.card α)

theorem card_le_two_pow_rankBits : Fintype.card α ≤ 2 ^ rankBits α :=
  Nat.le_pow_clog (by norm_num) _

/-- The rank code of a finite type: the index of an element under `Fintype.equivFin`, written in
`rankBits α` bits. No circuit computes it; it is used for state codes, never on a port. -/
noncomputable def rankCode : α ↪ (Fin (rankBits α) → Bool) :=
  ((Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb (card_le_two_pow_rankBits α))).trans
    (bitsEquivFin (rankBits α)).symm.toEmbedding

/-- The decoder of the rank code: the element a string codes, if any. -/
noncomputable def rankDecode : (Fin (rankBits α) → Bool) → Option α :=
  Function.partialInv (rankCode α)

variable {α}

@[simp] theorem rankDecode_rankCode (a : α) : rankDecode α (rankCode α a) = some a :=
  Function.partialInv_left (rankCode α).injective a

theorem rankCode_of_rankDecode_eq_some {x : Fin (rankBits α) → Bool} {a : α}
    (h : rankDecode α x = some a) : rankCode α a = x :=
  ((rankCode α).injective.isPartialInv a x).1 h

variable (α)

/-- `BitCode.rank` is the rank code. -/
theorem rank_width : (BitCode.rank α).width = rankBits α := rfl

theorem rank_enc (a : α) : (BitCode.rank α).enc a = rankCode α a := rfl

theorem rank_dec (x : Fin (rankBits α) → Bool) : (BitCode.rank α).dec x = rankDecode α x := rfl

end Rank

/-! ### Port codes -/

/-- **The code of a coherent port's address type.** Exactly five instances follow; there is no
generic or fallback instance. -/
class PortCode (α : Type) where
  /-- The code. -/
  bitCode : BitCode α

section Code

variable (α : Type) [PortCode α]

/-- The width of the code of a port type. -/
def bits : ℕ := (PortCode.bitCode (α := α)).width

/-- The code of a port type. -/
def code : α ↪ (Fin (bits α) → Bool) := (PortCode.bitCode (α := α)).enc

/-- The decoder: the element a string codes, if any. -/
def decode : (Fin (bits α) → Bool) → Option α := (PortCode.bitCode (α := α)).dec

variable {α}

@[simp] theorem decode_code (a : α) : decode α (code α a) = some a :=
  (PortCode.bitCode (α := α)).dec_enc a

theorem code_of_decode_eq_some {x : Fin (bits α) → Bool} {a : α} (h : decode α x = some a) :
    code α a = x :=
  (PortCode.bitCode (α := α)).enc_dec x a h

theorem card_le_two_pow_bits [Fintype α] : Fintype.card α ≤ 2 ^ bits α := by
  simpa using Fintype.card_le_of_embedding (code α)

end Code

/-- A bit vector as a string of bits. -/
def bitVecEquiv (w : ℕ) : BitVec w ≃ (Fin w → Bool) :=
  BitVec.equivFin.toEquiv.trans (bitsEquivFin w).symm

/-! ### The five port codes -/

section Ports

variable (P : Params)

/-- `ZMod 2` in one bit. -/
def zmod2Code : BitCode (ZMod 2) := BitCode.zmod 2 1 (by norm_num)

/-- A row by its index under `P.rowEnum`, in `⌈log₂ |Row|⌉` binary digits. -/
def rowCode : BitCode P.Row :=
  (BitCode.fin (Fintype.card P.Row) (Nat.clog 2 (Fintype.card P.Row))
    (Nat.le_pow_clog (by norm_num) _)).transfer P.rowEnum

/-- An output index `Fin P.n` in `⌈log₂ n⌉` binary digits. -/
def outIxCode : BitCode (Fin P.n) :=
  BitCode.fin P.n (Nat.clog 2 P.n) (Nat.le_pow_clog (by norm_num) _)

/-- The index of a domain. -/
def addrDomIdx : Dom → Fin 8
  | .setupRow => 0
  | .setupShared => 1
  | .addrH => 2
  | .addrF => 3
  | .checkExp => 4
  | .tweakExp => 5
  | .bit => 6
  | .out => 7

/-- The domain of an index. -/
def addrDomOf (k : Fin 8) : Dom :=
  ![.setupRow, .setupShared, .addrH, .addrF, .checkExp, .tweakExp, .bit, .out] k

/-- **The enumeration of the domains**, by cases (not `Fintype.equivFin`). -/
def addrDomEquiv : Dom ≃ Fin 8 where
  toFun := addrDomIdx
  invFun := addrDomOf
  left_inv d := by cases d <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- **The code of a domain's input**: the product of its components' codes, in the order of
`P.In`. -/
def inCode : (d : Dom) → BitCode (P.In d)
  | .setupRow => rowCode P
  | .setupShared => BitCode.unit
  | .addrH => (rowCode P).prod (zmod2Code.prod (P.keyCode.prod P.padCode))
  | .addrF => (rowCode P).prod (zmod2Code.prod P.padCode)
  | .checkExp => P.seedCode
  | .tweakExp => P.seedCode
  | .bit => P.saltCode.prod (P.seedCode.prod (P.checkCode.prod (zmod2Code.prod P.labCode)))
  | .out => P.outSaltCode.prod ((outIxCode P).prod (zmod2Code.prod P.labCode))

/-- **The code of the addresses**: the domain's index in three binary digits, then the code of
its input, then zeros up to the widest domain. -/
def addrCode : BitCode P.Addr := BitCode.taggedBy addrDomEquiv (inCode P)

/-- **The code of a packet**: the salt, the two offsets, then the row ciphertexts in the order of
`P.rowEnum`. -/
def packetCode : BitCode P.Packet :=
  P.saltCode.prod (P.offsetCode.prod (P.offsetCode.prod
    ((P.rowCtCode.pi (Fintype.card P.Row)).transfer (Equiv.arrowCongr P.rowEnum (Equiv.refl _)))))

/-- **The code of a first message** `P.Row → P.Key × (ZMod 2 → P.Pad)` (`P.Flight1`): per row
in the order of `P.rowEnum`, the key, then the two pads. -/
def flight1Code : BitCode (P.Row → P.Key × (ZMod 2 → P.Pad)) :=
  ((P.keyCode.prod (P.padCode.pi 2)).pi (Fintype.card P.Row)).transfer
    (Equiv.arrowCongr P.rowEnum (Equiv.refl _))

variable (n : ℕ) in
/-- **The code of a pair of digests**: the bits of the two bit vectors. -/
def digestsCode : BitCode (BitVec n × BitVec n) :=
  ((BitCode.bits n).transfer (bitVecEquiv n)).prod ((BitCode.bits n).transfer (bitVecEquiv n))

/-! The five instances. -/

instance addrPortCode : PortCode P.Addr := ⟨addrCode P⟩
instance packetPortCode : PortCode P.Packet := ⟨packetCode P⟩
instance flight1PortCode : PortCode (P.Row → P.Key × (ZMod 2 → P.Pad)) := ⟨flight1Code P⟩
instance digestsPortCode (n : ℕ) : PortCode (BitVec n × BitVec n) := ⟨digestsCode n⟩
instance seedPortCode : PortCode P.Seed := ⟨P.seedCode⟩

example : code P.Addr = (addrCode P).enc := rfl
example : code P.Packet = (packetCode P).enc := rfl
example : code (P.Row → P.Key × (ZMod 2 → P.Pad)) = (flight1Code P).enc := rfl
example (n : ℕ) : code (BitVec n × BitVec n) = (digestsCode n).enc := rfl
example : code P.Seed = P.seedCode.enc := rfl

end Ports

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

end QromOT.BatchOTq
