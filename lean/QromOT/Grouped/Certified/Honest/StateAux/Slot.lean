import QromOT.Efficiency.Honest.FrameTags
import QromOT.Efficiency.Reduction.Codec.Uniform

/-! # X2s: fixed-offset slots of fixed-width codes

A `Slot code F` names one field of type `F k` inside the words of a code family `code`: the
field sits at the polynomial-time offset `off k` with the width of its own code `field k`, so
reading it is `slice` and updating it is `put` (the binary `HonestQPTFrame` word operations).
Slots are built from the two halves of a product (`Slot.fst`, `Slot.snd`), moved along the
equivalence of a `transfer` (`Slot.transfer`), and nested (`Slot.comp`). `Slot.congr` resets the
typed getter and setter to extensionally equal ones (for example structure projections).

`Slot.read_ppt` and `Slot.write_ppt` are the polynomial-time word programs; `read_word` and
`write_word` are their exactness on canonical words.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.State
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global
open CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice put slice_lift put_lift)

/-! ## Two list identities for nested slots -/

theorem slice_slice (w : List Bool) {a b c d : ℕ} (h : b + c ≤ d) :
    slice (slice w a d) b c = slice w (a + b) c := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]

theorem put_put (w v : List Bool) {a b c d : ℕ} (h : b + c ≤ d) :
    put w a d (put (slice w a d) b c v) = put w (a + b) c v := by
  simp only [put, slice]
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
  have e1 : List.take (a + b) w = List.take a w ++ List.take b (List.drop a w) := by
    rw [List.take_add]
  have e2 : List.drop (a + b + c) w =
      List.take (d - (b + c)) (List.drop (a + (b + c)) w) ++ List.drop (a + d) w := by
    rw [Nat.add_assoc]
    conv_lhs => rw [← List.take_append_drop (d - (b + c)) (List.drop (a + (b + c)) w)]
    rw [List.drop_drop, show a + (b + c) + (d - (b + c)) = a + d by omega]
  rw [e1, e2]
  simp only [List.append_assoc]

/-! ## Slots -/

/-- A field of type `F k` at a fixed, polynomial-time offset of the words of `code k`. -/
structure Slot {M : ℕ → Type} (code : ∀ k, BitCode (M k)) (F : ℕ → Type) where
  field : ∀ k, BitCode (F k)
  get : ∀ k, M k → F k
  set : ∀ k, M k → F k → M k
  off : ℕ → ℕ
  off_ppt : ComputableInPolyTime off encUnary encUnary
  width : HasWidth field
  fits : ∀ k, off k + (field k).width ≤ (code k).width
  slice_word : ∀ k m, slice (word (code k) m) (off k) (field k).width = word (field k) (get k m)
  put_word : ∀ k m v,
    put (word (code k) m) (off k) (field k).width (word (field k) v) = word (code k) (set k m v)

namespace Slot

variable {M F G : ℕ → Type} {code : ∀ k, BitCode (M k)}

/-- The word program reading the slot: `(k, w) ↦ slice w (off k) width`. -/
def read (s : Slot code F) (x : ℕ × List Bool) : List Bool :=
  slice x.2 (s.off x.1) (s.field x.1).width

/-- The word program updating the slot: `((k, w), v) ↦ put w (off k) width v`. -/
def write (s : Slot code F) (x : (ℕ × List Bool) × List Bool) : List Bool :=
  put x.1.2 (s.off x.1.1) (s.field x.1.1).width x.2

theorem read_word (s : Slot code F) (k : ℕ) (m : M k) :
    s.read (k, word (code k) m) = word (s.field k) (s.get k m) := s.slice_word k m

theorem write_word (s : Slot code F) (k : ℕ) (m : M k) (v : F k) :
    s.write ((k, word (code k) m), word (s.field k) v) = word (code k) (s.set k m v) :=
  s.put_word k m v

/-- Reading a slot inside any polynomial-time program. -/
theorem slice_ppt (s : Slot code F) {α : Type} {input : α ↪ List Bool} {κ : α → ℕ}
    {w : α → List Bool} (hκ : ComputableInPolyTime κ input encUnary)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => slice (w a) (s.off (κ a)) (s.field (κ a)).width) input encBits :=
  slice_lift hw (s.off_ppt.comp hκ) (s.width.comp hκ)

/-- Updating a slot inside any polynomial-time program. -/
theorem put_ppt (s : Slot code F) {α : Type} {input : α ↪ List Bool} {κ : α → ℕ}
    {w v : α → List Bool} (hκ : ComputableInPolyTime κ input encUnary)
    (hw : ComputableInPolyTime w input encBits) (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun a => put (w a) (s.off (κ a)) (s.field (κ a)).width (v a))
      input encBits :=
  put_lift hw hv (s.off_ppt.comp hκ) (s.width.comp hκ)

theorem read_ppt (s : Slot code F) : ComputableInPolyTime s.read encSizedWord encBits :=
  s.slice_ppt (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

theorem write_ppt (s : Slot code F) :
    ComputableInPolyTime s.write (encProd encSizedWord encBits) encBits :=
  s.put_ppt ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

/-- Reset the getter and setter to extensionally equal ones. -/
def congr (s : Slot code F) (get : ∀ k, M k → F k) (set : ∀ k, M k → F k → M k)
    (hg : ∀ k m, s.get k m = get k m) (hs : ∀ k m v, s.set k m v = set k m v) : Slot code F where
  field := s.field
  get := get
  set := set
  off := s.off
  off_ppt := s.off_ppt
  width := s.width
  fits := s.fits
  slice_word k m := by rw [← hg]; exact s.slice_word k m
  put_word k m v := by rw [← hs]; exact s.put_word k m v

/-- The left half of a product. -/
def fst {X Y : ℕ → Type} (A : ∀ k, BitCode (X k)) (B : ∀ k, BitCode (Y k)) (hA : HasWidth A) :
    Slot (fun k => (A k).prod (B k)) X where
  field := A
  get _ m := m.1
  set _ m v := (v, m.2)
  off _ := 0
  off_ppt := ComputableInPolyTime.const 0
  width := hA
  fits k := by simp
  slice_word k m := by
    rw [word_prod, ← length_word (A k) m.1]
    simp [slice]
  put_word k m v := by
    rw [word_prod, word_prod, ← length_word (A k) m.1]
    simp [put]

/-- The right half of a product. -/
def snd {X Y : ℕ → Type} (A : ∀ k, BitCode (X k)) (B : ∀ k, BitCode (Y k)) (hA : HasWidth A)
    (hB : HasWidth B) : Slot (fun k => (A k).prod (B k)) Y where
  field := B
  get _ m := m.2
  set _ m v := (m.1, v)
  off k := (A k).width
  off_ppt := hA
  width := hB
  fits k := by simp
  slice_word k m := by
    rw [word_prod, ← length_word (A k) m.1, ← length_word (B k) m.2]
    simp [slice]
  put_word k m v := by
    rw [word_prod, word_prod, ← length_word (A k) m.1, ← length_word (B k) m.2]
    simp [put]

/-- A slot of the image of a `transfer`. -/
def transfer {Y : ℕ → Type} (s : Slot code F) (e : ∀ k, Y k ≃ M k) :
    Slot (fun k => (code k).transfer (e k)) F where
  field := s.field
  get k y := s.get k (e k y)
  set k y v := (e k).symm (s.set k (e k y) v)
  off := s.off
  off_ppt := s.off_ppt
  width := s.width
  fits := s.fits
  slice_word k y := s.slice_word k (e k y)
  put_word k y v := by
    change _ = word (code k) (e k ((e k).symm _))
    rw [Equiv.apply_symm_apply]
    exact s.put_word k (e k y) v

/-- A slot of a slot. -/
def comp (s : Slot code F) (t : Slot s.field G) : Slot code G where
  field := t.field
  get k m := t.get k (s.get k m)
  set k m v := s.set k m (t.set k (s.get k m) v)
  off k := s.off k + t.off k
  off_ppt := ComputableInPolyTime.unary_add' s.off_ppt t.off_ppt
  width := t.width
  fits k := by have := s.fits k; have := t.fits k; omega
  slice_word k m := by
    rw [← slice_slice _ (t.fits k), s.slice_word, t.slice_word]
  put_word k m v := by
    rw [← put_put _ _ (t.fits k), s.slice_word, t.put_word, s.put_word]

@[simp] theorem comp_get (s : Slot code F) (t : Slot s.field G) (k : ℕ) (m : M k) :
    (s.comp t).get k m = t.get k (s.get k m) := rfl

@[simp] theorem comp_set (s : Slot code F) (t : Slot s.field G) (k : ℕ) (m : M k) (v : G k) :
    (s.comp t).set k m v = s.set k m (t.set k (s.get k m) v) := rfl

end Slot

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
