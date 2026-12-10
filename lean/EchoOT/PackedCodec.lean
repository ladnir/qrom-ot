module

public import EchoOT.PackedInstance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Canonical words for the single-OT setup and packet fields

The proof provider supplies a proof encoding. Residues use their least nonnegative
representatives in binary, vectors and matrices use framed lists, and an OT string
occupies exactly its declared number of bits.
-/
public section
namespace EchoOT.PackedCodec
open LocalUC Turing.MultiTapeTM
variable {α β : Type}

/-- An efficient partial reader may accept several presentations. Comparing its result's
encoding to the input at the external port enforces uniqueness. -/
structure Format (α : Type) where
  enc : α ↪ Word
  read : Word → Option α
  roundtrip : ∀ a, read (enc a) = some a

namespace Format
def checked (F : Format α) : Codec α where
  encode := F.enc
  decode w := (F.read w).bind fun x => if F.enc x = w then some x else none
  decode_encode a := by simp [F.roundtrip]
  canonical := by
    intro w a h
    cases hr : F.read w with
    | none => simp [hr] at h
    | some b =>
      by_cases he : F.enc b = w <;> simp [hr, he] at h
      exact h ▸ he

def ofCodec (c : Codec α) : Format α where
  enc := ⟨c.encode, fun a b h => Option.some.inj <| by simpa only [c.decode_encode] using congrArg c.decode h⟩
  read := c.decode
  roundtrip := c.decode_encode

def mapped (e : α ≃ β) (f : Format β) : Format α where
  enc := e.toEmbedding.trans f.enc
  read w := (f.read w).map e.symm
  roundtrip a := by simp [f.roundtrip]

def binaryNat : Format ℕ where
  enc := encNat
  read w := some (Decoder.nat.decode w)
  roundtrip n := congrArg some (Decoder.nat.decode_enc n)

def unit : Format Unit where
  enc := ⟨fun _ => [],fun _ _ _ => Subsingleton.elim _ _⟩
  read _ := some ()
  roundtrip _ := rfl

def bit : Format Bool where
  enc := encBool
  read w := some (Decoder.bool.decode w)
  roundtrip b := congrArg some (Decoder.bool.decode_enc b)

def pair (f : Format α) (g : Format β) : Format (α × β) where
  enc := encPair f.enc g.enc
  read w := do return (← f.read (unframe w), ← g.read (dropFrame w))
  roundtrip := by rintro ⟨a,b⟩; simp [f.roundtrip,g.roundtrip]

def sum (f : Format α) (g : Format β) : Format (α ⊕ β) where
  enc := encSum f.enc g.enc
  read
    | false :: w => Sum.inl <$> f.read w
    | true :: w => Sum.inr <$> g.read w
    | [] => none
  roundtrip x := by cases x <;> simp [f.roundtrip,g.roundtrip]

def optional (f : Format α) : Format (Option α) where
  enc := encOption f.enc
  read
    | [] => some none
    | true :: w => some <$> f.read w
    | _ => none
  roundtrip x := by cases x <;> simp [f.roundtrip]

def ofFn (k : ℕ) : (Fin k → α) ↪ List α :=
  ⟨List.ofFn, fun _ _ h => List.ofFn_inj.mp h⟩

def asVector (k : ℕ) (xs : List α) : Option (Fin k → α) :=
  let a := xs.toArray
  if h : a.size = k then some fun i => a[i.val]'(h ▸ i.isLt) else none

theorem asVector_ofFn (k : ℕ) (v : Fin k → α) : asVector k (List.ofFn v) = some v := by
  simp [asVector]

def bits (k : ℕ) : Format (Bits k) where
  enc := ofFn k
  read := asVector k
  roundtrip := asVector_ofFn k

private theorem readList (f : Format α) (l : List α) :
    (l.map f.enc).mapM f.read = some l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [List.mapM_cons,f.roundtrip,ih]

def vector (k : ℕ) (f : Format α) : Format (Fin k → α) where
  enc := (ofFn k).trans (encList f.enc)
  read w := (frames w).mapM f.read >>= asVector k
  roundtrip v := by
    change ((frames (encList f.enc (List.ofFn v))).mapM f.read).bind (asVector k) = some v
    rw [frames_encList, readList]; exact asVector_ofFn k v

def branches (f : Format α) : Format (Bool → α) :=
  mapped (Equiv.boolArrowEquivProd α) (pair f f)

def residue (q : ℕ) [NeZero q] : Format (ZMod q) where
  enc := (⟨ZMod.val, ZMod.val_injective q⟩ : ZMod q ↪ ℕ).trans encNat
  read w := let n := Decoder.nat.decode w
            if n < q then some (n : ZMod q) else none
  roundtrip a := by
    change (if Decoder.nat.decode (encNat a.val) < q then some ((Decoder.nat.decode (encNat a.val) : ℕ) : ZMod q) else none) = _
    simp only [Decoder.nat.decode_enc, a.val_lt, ↓reduceIte]
    exact congrArg some (ZMod.natCast_zmod_val a)

end Format
end EchoOT.PackedCodec
