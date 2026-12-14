import QromOT.Efficiency.Honest.FallbackInit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-! Word programs for deterministic operations in the honest OT equations. -/

noncomputable section
namespace QromOT.BatchOT.Global.HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts

abbrev Word := List Bool
abbrev Sized := ℕ × Word
abbrev BinaryInput := ℕ × (Word × Word)
abbrev encSized := encProd encUnary encBits
abbrev encBinary := encProd encUnary (encProd encBits encBits)

/-- A primitive operates on encoded inputs and is total on ambient words. -/
structure Unary {X Y : ℕ → Type} (cx : ∀ k, BitCode (X k)) (cy : ∀ k, BitCode (Y k))
    (op : ∀ k, X k → Y k) where
  run : Sized → Word
  ppt : ComputableInPolyTime run encSized encBits
  exact : ∀ k x, run (k,word (cx k) x) = word (cy k) (op k x)

/-- A binary primitive shares the unary security parameter between both operands. -/
structure Binary {X Y Z : ℕ → Type} (cx : ∀ k, BitCode (X k)) (cy : ∀ k, BitCode (Y k))
    (cz : ∀ k, BitCode (Z k)) (op : ∀ k, X k → Y k → Z k) where
  run : BinaryInput → Word
  ppt : ComputableInPolyTime run encBinary encBits
  exact : ∀ k x y, run (k,word (cx k) x,word (cy k) y) = word (cz k) (op k x y)

/-- Only algebra operations on individual fields are needed in the public
flight equations. Matrix generation and lattice operations use separate typed
inputs in the row programs. -/
structure Algebra (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) where
  labAdd : Binary (fun k => (F k).labCode) (fun k => (F k).labCode)
    (fun k => (F k).labCode) (fun _ x y => x + y)
  keyAdd : Binary (fun k => (F k).keyCode) (fun k => (F k).keyCode)
    (fun k => (F k).keyCode) (fun _ x y => x + y)
  keySub : Binary (fun k => (F k).keyCode) (fun k => (F k).keyCode)
    (fun k => (F k).keyCode) (fun _ x y => x - y)
  padAdd : Binary (fun k => (F k).padCode) (fun k => (F k).padCode)
    (fun k => (F k).padCode) (fun _ x y => x + y)
  msgAdd : Binary (fun k => (D k).message) (fun k => (D k).message)
    (fun k => (D k).message) (fun _ x y => x + y)
  parity : Unary (fun k => (F k).labCode) (fun _ => zmod2Code) (fun k x => (F k).π x)
  zero : ℕ → Word
  zero_ppt : ComputableInPolyTime zero encUnary encBits
  zero_exact : ∀ k, zero k = word (F k).labCode 0

theorem Unary.lift {X Y : ℕ → Type} {cx : ∀ k, BitCode (X k)} {cy : ∀ k, BitCode (Y k)}
    {op : ∀ k, X k → Y k} (d : Unary cx cy op) {α : Type} {input : α ↪ Word}
    {k : α → ℕ} {x : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => d.run (k a,x a)) input encBits := d.ppt.comp (hk.prod hx)

theorem Binary.lift {X Y Z : ℕ → Type} {cx : ∀ k, BitCode (X k)} {cy : ∀ k, BitCode (Y k)}
    {cz : ∀ k, BitCode (Z k)} {op : ∀ k, X k → Y k → Z k} (d : Binary cx cy cz op)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {x y : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hx : ComputableInPolyTime x input encBits)
    (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun a => d.run (k a,x a,y a)) input encBits := d.ppt.comp (hk.prod (hx.prod hy))

/-- The only interpretation of branch words uses the canonical one-bit code. -/
def branch (w : Word) : Bool := w.headD false

theorem branch_word (x : ZMod 2) : branch (word zmod2Code x) = decide (x = 1) := by
  revert x
  decide

def xor (x y : Word) : Word := [branch x ^^ branch y]

theorem xor_word (x y : ZMod 2) :
    xor (word zmod2Code x) (word zmod2Code y) = word zmod2Code (x + y) := by
  revert x y
  decide

theorem branch_lift {α : Type} {input : α ↪ Word} {x : α → Word}
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => branch (x a)) input encBool :=
  (ComputableInPolyTime.headD false).comp hx

theorem xor_lift {α : Type} {input : α ↪ Word} {x y : α → Word}
    (hx : ComputableInPolyTime x input encBits) (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun a => xor (x a) (y a)) input encBits :=
  ComputableInPolyTime.bitsCons (ComputableInPolyTime.bool_xor.comp
    ((branch_lift hx).prod (branch_lift hy))) (ComputableInPolyTime.const [])

/-- A masked label add only needs the group operation on individual labels. -/
def addMasked {F : ℕ → Params} {D} (A : Algebra F D) (k : ℕ) (s a z : Word) : Word :=
  if branch a then A.labAdd.run (k,s,z) else s

private theorem addMasked_one (a : ZMod 2) : a = if a = 1 then 1 else 0 := by
  revert a
  decide

theorem addMasked_word {F : ℕ → Params} {D} (A : Algebra F D) (k : ℕ)
    (s z : (F k).L) (a : ZMod 2) :
    addMasked A k (word (F k).labCode s) (word zmod2Code a) (word (F k).labCode z) =
      word (F k).labCode (s + a • z) := by
  rw [addMasked, branch_word]
  by_cases h : a = 1
  · simp [h, A.labAdd.exact]
  · have ha : a = 0 := (addMasked_one a).trans (ite_eq_right h)
    simp [ha]

theorem addMasked_lift {F : ℕ → Params} {D} (A : Algebra F D)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {s a z : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime s input encBits)
    (ha : ComputableInPolyTime a input encBits) (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun x => addMasked A (k x) (s x) (a x) (z x)) input encBits :=
  (branch_lift ha).ite (A.labAdd.lift hk hs hz) hs

/-- The public label normalization used in both tag and payload addresses. -/
def lamWord {F : ℕ → Params} {D} (A : Algebra F D) (k : ℕ) (delta v z : Word) : Word :=
  addMasked A k z (xor v (A.parity.run (k,z))) delta

theorem lamWord_exact {F : ℕ → Params} {D} (A : Algebra F D) (k : ℕ)
    (delta z : (F k).L) (v : ZMod 2) :
    lamWord A k (word (F k).labCode delta) (word zmod2Code v) (word (F k).labCode z) =
      word (F k).labCode (lam (F k).π delta v z) := by
  simp only [lamWord, A.parity.exact, xor_word, addMasked_word, lam]

theorem lamWord_lift {F : ℕ → Params} {D} (A : Algebra F D)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {delta v z : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hd : ComputableInPolyTime delta input encBits)
    (hv : ComputableInPolyTime v input encBits) (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun x => lamWord A (k x) (delta x) (v x) (z x)) input encBits :=
  addMasked_lift A hk hz (xor_lift hv (A.parity.lift hk hz)) hd

end QromOT.BatchOT.Global.HonestQPTField
