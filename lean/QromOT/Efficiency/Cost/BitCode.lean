module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Log
public import CslibFrontier.Foundations.Data.BitString.BitVec

/-! # Bit codes: fixed-width binary codes with a decoder (B2m)

A `BitCode X` is an injective code `X ↪ (Fin width → Bool)` with its decoder: `dec b = some x`
exactly when `b` is the code of `x`. It carries no circuit and no price; it is the data the
protocol model needs to put a typed value on the wires of a coherent oracle port.

The constructors are the data parts of the address codecs of `Work/BoolCost/AddrCodec.lean`
(B2a-1), with the same widths, the same bit order and the same encodings and decoders, so that
the bridge `Work/BoolCost/AddrCodecBridge.lean` identifies them by `rfl`:

* `bits n` (a word codes itself), `unit` (no bits), `bool` (one bit);
* `fin n w h`, `zmod q w h`: `w` binary digits of the value, least significant first; a word is a
  code iff its value is below the bound;
* `prod` (the two codes side by side), `pi k` (`k` blocks), `transfer` (along an equivalence);
* `taggedBy e A`: the sum over an enumeration `e : ι ≃ Fin t` of the summands, the tag `e i` in
  `tagWidth t = ⌈log₂ t⌉` binary digits, then the summand's code padded with zeros up to the
  widest summand (`supWidth e A`); `tagged A` for `ι = Fin t`;
* `rank α`: the index of an element under `Fintype.equivFin`, in `⌈log₂ |α|⌉` bits. This is the
  old code of the oracle ports. It is kept for the defaults of the profile fields during the
  B2m migration and for state codes; no circuit computes it.

The word helpers (`natBits`, `bitsVal`, `leftBits`, `rightBits`, `block`, `unblock`, `padBits`,
`unpadBits`) are copies, under `BitCode.`, of those of `Work/BoolCost/{Codec,Closure,AddrCodec}`,
which are not `module` files and cannot be imported here.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

/-- **A bit code**: an injective code of `X` in `width` bits, and its decoder. -/
structure BitCode (X : Type) where
  /-- The number of bits. -/
  width : ℕ
  /-- The code. -/
  enc : X ↪ (Fin width → Bool)
  /-- The value a word codes, if any. -/
  dec : (Fin width → Bool) → Option X
  dec_enc : ∀ x, dec (enc x) = some x
  enc_dec : ∀ b x, dec b = some x → enc x = b

namespace BitCode

variable {X Y : Type}

theorem dec_eq_some_iff (c : BitCode X) (b : Fin c.width → Bool) (x : X) :
    c.dec b = some x ↔ c.enc x = b :=
  ⟨c.enc_dec b x, fun h => h ▸ c.dec_enc x⟩

/-! ### Words (copies of the `Work/BoolCost` helpers) -/

/-- The low `w` bits of `k`, least significant first. -/
def natBits (w k : ℕ) : Fin w → Bool := fun i => (BitVec.ofNat w k).getLsbD i.val

/-- The value of a word read in binary, least significant bit first. -/
def bitsVal {w : ℕ} (x : Fin w → Bool) : ℕ := (BitString.equivBitVec x).toNat

theorem equivBitVec_natBits (w k : ℕ) : BitString.equivBitVec (natBits w k) = BitVec.ofNat w k :=
  BitString.equivBitVec_getLsbD _

@[simp] theorem bitsVal_natBits (w k : ℕ) : bitsVal (natBits w k) = k % 2 ^ w := by
  simp [bitsVal, equivBitVec_natBits]

theorem bitsVal_lt {w : ℕ} (x : Fin w → Bool) : bitsVal x < 2 ^ w :=
  (BitString.equivBitVec x).isLt

@[simp] theorem natBits_bitsVal {w : ℕ} (x : Fin w → Bool) : natBits w (bitsVal x) = x := by
  funext i
  simp [natBits, bitsVal]

theorem natBits_inj {w k k' : ℕ} (hk : k < 2 ^ w) (hk' : k' < 2 ^ w)
    (h : natBits w k = natBits w k') : k = k' := by
  have := congrArg bitsVal h
  simp only [bitsVal_natBits, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
  exact this

/-- The first `a` bits of a word of `a + b` bits. -/
def leftBits {a b : ℕ} (x : Fin (a + b) → Bool) : Fin a → Bool := fun i => x (Fin.castAdd b i)

/-- The last `b` bits of a word of `a + b` bits. -/
def rightBits {a b : ℕ} (x : Fin (a + b) → Bool) : Fin b → Bool := fun i => x (Fin.natAdd a i)

@[simp] theorem leftBits_append {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    leftBits (Fin.append x y) = x := funext fun i => Fin.append_left x y i

@[simp] theorem rightBits_append {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    rightBits (Fin.append x y) = y := funext fun i => Fin.append_right x y i

@[simp] theorem append_leftBits_rightBits {a b : ℕ} (x : Fin (a + b) → Bool) :
    Fin.append (leftBits x) (rightBits x) = x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [leftBits]
  · simp [rightBits]

/-- Block `i` of a word of `k` blocks of `w` bits. -/
def block {k w : ℕ} (x : Fin (k * w) → Bool) (i : Fin k) : Fin w → Bool :=
  fun j => x (finProdFinEquiv (i, j))

/-- Lay out `k` blocks of `w` bits as one word of `k * w` bits. -/
def unblock {k w : ℕ} (y : Fin k → Fin w → Bool) : Fin (k * w) → Bool :=
  fun t => y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

@[simp] theorem block_unblock {k w : ℕ} (y : Fin k → Fin w → Bool) : block (unblock y) = y := by
  funext i j
  simp [block, unblock]

@[simp] theorem unblock_block {k w : ℕ} (x : Fin (k * w) → Bool) : unblock (block x) = x := by
  funext t
  show x (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) = x t
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

theorem unblock_injective {k w : ℕ} :
    Function.Injective (unblock : (Fin k → Fin w → Bool) → _) :=
  fun y y' h => by rw [← block_unblock y, h, block_unblock]

/-- A word of `w` bits followed by zeros up to `W` bits (truncated if `W < w`). -/
def padBits (W : ℕ) {w : ℕ} (y : Fin w → Bool) : Fin W → Bool :=
  fun i => if h : i.val < w then y ⟨i.val, h⟩ else false

/-- The first `w ≤ W` bits of a word. -/
def unpadBits {W : ℕ} (w : ℕ) (hw : w ≤ W) (z : Fin W → Bool) : Fin w → Bool :=
  fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hw⟩

theorem unpadBits_padBits {W w : ℕ} (hw : w ≤ W) (y : Fin w → Bool) :
    unpadBits w hw (padBits W y) = y := by
  funext i
  simp [unpadBits, padBits, i.isLt]

theorem padBits_unpadBits {W w : ℕ} (hw : w ≤ W) (z : Fin W → Bool)
    (hz : ∀ j : Fin W, w ≤ j.val → z j = false) : padBits W (unpadBits w hw z) = z := by
  funext j
  unfold padBits unpadBits
  split_ifs with h
  · rfl
  · exact (hz j (by omega)).symm

theorem padBits_injective {W w : ℕ} (hw : w ≤ W) :
    Function.Injective (padBits W : (Fin w → Bool) → Fin W → Bool) := fun y y' h => by
  rw [← unpadBits_padBits hw y, h, unpadBits_padBits]

/-! ### Base types -/

/-- **Words code themselves**; every word is a code. -/
def bits (n : ℕ) : BitCode (Fin n → Bool) where
  width := n
  enc := ⟨_root_.id, Function.injective_id⟩
  dec b := some b
  dec_enc _ := rfl
  enc_dec _ _ h := (Option.some_inj.1 h).symm

@[simp] theorem bits_width (n : ℕ) : (bits n).width = n := rfl
@[simp] theorem bits_enc (n : ℕ) (b : Fin n → Bool) : (bits n).enc b = b := rfl

/-- **`Unit` in no bits.** -/
def unit : BitCode Unit where
  width := 0
  enc := ⟨fun _ => fun i => i.elim0, fun _ _ _ => rfl⟩
  dec _ := some ()
  dec_enc _ := rfl
  enc_dec _ _ _ := funext fun i => i.elim0

@[simp] theorem unit_width : unit.width = 0 := rfl

/-- **One bit.** -/
def bool : BitCode Bool where
  width := 1
  enc := ⟨fun x => fun _ => x, fun _ _ h => congrFun h 0⟩
  dec := fun b : Fin 1 → Bool => some (b 0)
  dec_enc _ := rfl
  enc_dec b x h := by
    have hx : b 0 = x := Option.some_inj.1 h
    funext i
    rw [Subsingleton.elim i 0, ← hx]
    rfl

@[simp] theorem bool_width : bool.width = 1 := rfl

/-- **`Fin n` in `w` binary digits**, `n ≤ 2 ^ w`: a word is a code iff its value is below `n`. -/
def fin (n w : ℕ) (h : n ≤ 2 ^ w) : BitCode (Fin n) where
  width := w
  enc := ⟨fun i => natBits w i.val, fun i j hij => Fin.ext (natBits_inj (by omega) (by omega) hij)⟩
  dec := fun b : Fin w → Bool => if hb : bitsVal b < n then some ⟨bitsVal b, hb⟩ else none
  dec_enc i := by
    have hi : bitsVal (natBits w i.val) = i.val := by
      rw [bitsVal_natBits, Nat.mod_eq_of_lt (by omega)]
    show (if hb : bitsVal (natBits w i.val) < n then some (⟨_, hb⟩ : Fin n) else none) = some i
    split_ifs with hc
    · exact congrArg some (Fin.ext hi)
    · exact absurd (by rw [hi]; exact i.isLt) hc
  enc_dec b i hb := by
    show natBits w i.val = b
    change (if hb : bitsVal b < n then some (⟨bitsVal b, hb⟩ : Fin n) else none) = some i at hb
    by_cases hlt : bitsVal b < n
    · simp only [hlt, ↓reduceDIte, Option.some_inj] at hb
      subst hb
      exact natBits_bitsVal b
    · simp [hlt] at hb

@[simp] theorem fin_width (n w : ℕ) (h : n ≤ 2 ^ w) : (fin n w h).width = w := rfl
@[simp] theorem fin_enc (n w : ℕ) (h : n ≤ 2 ^ w) (i : Fin n) :
    (fin n w h).enc i = natBits w i.val := rfl

/-- **`ZMod q` in `w` binary digits** of the canonical representative, `q ≤ 2 ^ w`: a word is a
code iff its value is below `q`. -/
def zmod (q w : ℕ) [NeZero q] (h : q ≤ 2 ^ w) : BitCode (ZMod q) where
  width := w
  enc := ⟨fun x => natBits w x.val, fun x y hxy => ZMod.val_injective q
    (natBits_inj (lt_of_lt_of_le (ZMod.val_lt x) h) (lt_of_lt_of_le (ZMod.val_lt y) h) hxy)⟩
  dec := fun b : Fin w → Bool => if bitsVal b < q then some (bitsVal b : ZMod q) else none
  dec_enc x := by
    have hx : bitsVal (natBits w x.val) = x.val := by
      rw [bitsVal_natBits, Nat.mod_eq_of_lt (by have := ZMod.val_lt x; omega)]
    show (if bitsVal (natBits w x.val) < q then some (bitsVal (natBits w x.val) : ZMod q)
      else none) = some x
    rw [hx]
    split_ifs with hc
    · rw [ZMod.natCast_zmod_val]
    · exact absurd (ZMod.val_lt x) hc
  enc_dec b x hb := by
    show natBits w x.val = b
    change (if bitsVal b < q then some (bitsVal b : ZMod q) else none) = some x at hb
    by_cases hlt : bitsVal b < q
    · simp only [hlt, ↓reduceIte, Option.some_inj] at hb
      subst hb
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact natBits_bitsVal b
    · simp [hlt] at hb

@[simp] theorem zmod_width (q w : ℕ) [NeZero q] (h : q ≤ 2 ^ w) : (zmod q w h).width = w := rfl
@[simp] theorem zmod_enc (q w : ℕ) [NeZero q] (h : q ≤ 2 ^ w) (x : ZMod q) :
    (zmod q w h).enc x = natBits w x.val := rfl

/-! ### Products, tuples, transfers -/

/-- The decoder of a pair: both halves decode. -/
def prodDec (A : BitCode X) (B : BitCode Y) (b : Fin (A.width + B.width) → Bool) :
    Option (X × Y) :=
  (A.dec (leftBits b)).bind fun x => (B.dec (rightBits b)).map fun y => (x, y)

/-- **Pairs**: the two codes side by side. -/
def prod (A : BitCode X) (B : BitCode Y) : BitCode (X × Y) where
  width := A.width + B.width
  enc := ⟨fun p => Fin.append (A.enc p.1) (B.enc p.2), fun p p' h => by
    have h1 := congrArg leftBits h
    have h2 := congrArg rightBits h
    simp only [leftBits_append, rightBits_append] at h1 h2
    exact Prod.ext (A.enc.injective h1) (B.enc.injective h2)⟩
  dec := prodDec A B
  dec_enc p := by
    show prodDec A B (Fin.append (A.enc p.1) (B.enc p.2)) = some p
    simp [prodDec, A.dec_enc, B.dec_enc]
  enc_dec b p hb := by
    show Fin.append (A.enc p.1) (B.enc p.2) = b
    unfold prodDec at hb
    rcases hA : A.dec (leftBits b) with _ | x
    · simp [hA] at hb
    · rcases hB : B.dec (rightBits b) with _ | y
      · simp [hA, hB] at hb
      · simp only [hA, hB, Option.bind_some, Option.map_some, Option.some_inj] at hb
        subst hb
        rw [A.enc_dec _ _ hA, B.enc_dec _ _ hB]
        exact append_leftBits_rightBits (a := A.width) (b := B.width) b

@[simp] theorem prod_width (A : BitCode X) (B : BitCode Y) :
    (A.prod B).width = A.width + B.width := rfl
@[simp] theorem prod_enc (A : BitCode X) (B : BitCode Y) (p : X × Y) :
    (A.prod B).enc p = Fin.append (A.enc p.1) (B.enc p.2) := rfl

/-- The decoder of a tuple: every block decodes. -/
def piDec (k : ℕ) (A : BitCode X) (b : Fin (k * A.width) → Bool) : Option (Fin k → X) :=
  if h : ∀ i, (A.dec (block b i)).isSome then some fun i => (A.dec (block b i)).get (h i)
  else none

/-- **Tuples** `Fin k → X`: the codes of the components as consecutive blocks. -/
def pi (k : ℕ) (A : BitCode X) : BitCode (Fin k → X) where
  width := k * A.width
  enc := ⟨fun v => unblock fun i => A.enc (v i), fun _ _ h =>
    funext fun i => A.enc.injective (congrFun (unblock_injective h) i)⟩
  dec := piDec k A
  dec_enc v := by
    show piDec k A (unblock fun i => A.enc (v i)) = some v
    have h : ∀ i, (A.dec (block (unblock fun i => A.enc (v i)) i)).isSome := fun i => by
      simp [A.dec_enc]
    unfold piDec
    split_ifs
    refine congrArg some (funext fun i => ?_)
    simp [A.dec_enc]
  enc_dec b v hb := by
    show unblock (fun i => A.enc (v i)) = b
    unfold piDec at hb
    split_ifs at hb with h
    · simp only [Option.some_inj] at hb
      subst hb
      conv_rhs => rw [← unblock_block b]
      refine congrArg unblock (funext fun i => A.enc_dec _ _ ?_)
      exact (Option.some_get (h i)).symm

@[simp] theorem pi_width (k : ℕ) (A : BitCode X) : (A.pi k).width = k * A.width := rfl
@[simp] theorem pi_enc (k : ℕ) (A : BitCode X) (v : Fin k → X) :
    (A.pi k).enc v = unblock fun i => A.enc (v i) := rfl

/-- **Transfer along an equivalence** `e : Y ≃ X`; the same words. -/
def transfer (A : BitCode X) (e : Y ≃ X) : BitCode Y where
  width := A.width
  enc := ⟨fun y => A.enc (e y), fun _ _ h => e.injective (A.enc.injective h)⟩
  dec b := (A.dec b).map e.symm
  dec_enc y := by
    show (A.dec (A.enc (e y))).map e.symm = some y
    rw [A.dec_enc]
    simp
  enc_dec b y hb := by
    show A.enc (e y) = b
    rcases hA : A.dec b with _ | x
    · simp [hA] at hb
    · simp only [hA, Option.map_some, Option.some_inj] at hb
      subst hb
      rw [Equiv.apply_symm_apply, A.enc_dec _ _ hA]

@[simp] theorem transfer_width (A : BitCode X) (e : Y ≃ X) : (A.transfer e).width = A.width :=
  rfl
@[simp] theorem transfer_enc (A : BitCode X) (e : Y ≃ X) (y : Y) :
    (A.transfer e).enc y = A.enc (e y) := rfl

/-! ### The tagged sum -/

/-- The number of tag digits for `t` summands: `⌈log₂ t⌉`. -/
def tagWidth (t : ℕ) : ℕ := Nat.clog 2 t

theorem le_two_pow_tagWidth (t : ℕ) : t ≤ 2 ^ tagWidth t := Nat.le_pow_clog Nat.one_lt_two t

section Tagged

variable {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {F : ι → Type} (A : (i : ι) → BitCode (F i))

/-- The width of the widest summand. -/
def supWidth : ℕ := Finset.univ.sup fun k : Fin t => (A (e.symm k)).width

theorem le_supWidth (i : ι) : (A i).width ≤ supWidth e A := by
  have := Finset.le_sup (f := fun k : Fin t => (A (e.symm k)).width) (Finset.mem_univ (e i))
  rw [Equiv.symm_apply_apply] at this
  exact this

/-- `supWidth` is the least bound of the summands' widths. -/
theorem supWidth_le {m : ℕ} (h : ∀ i, (A i).width ≤ m) : supWidth e A ≤ m :=
  Finset.sup_le fun k _ => h (e.symm k)

/-- The code of `⟨i, x⟩`: the tag `e i`, then the code of `x` padded with zeros. -/
def taggedEnc (p : Σ i, F i) : Fin (tagWidth t + supWidth e A) → Bool :=
  Fin.append (natBits (tagWidth t) (e p.1).val) (padBits (supWidth e A) ((A p.1).enc p.2))

theorem bitsVal_tag (k : Fin t) : bitsVal (natBits (tagWidth t) k.val) = k.val := by
  rw [bitsVal_natBits, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt (le_two_pow_tagWidth t))]

theorem taggedEnc_injective : Function.Injective (taggedEnc e A) := by
  rintro ⟨i, x⟩ ⟨i', x'⟩ h
  have h1 := congrArg (fun b => bitsVal (leftBits b)) h
  simp only [taggedEnc, leftBits_append, bitsVal_tag] at h1
  have hi : i = i' := e.injective (Fin.ext h1)
  subst hi
  have h2 := congrArg rightBits h
  simp only [taggedEnc, rightBits_append] at h2
  rw [(A i).enc.injective (padBits_injective (le_supWidth e A i) h2)]

/-- The decoder of the tagged sum: the tag names a summand, the component decodes, and the
padding is zero. -/
def taggedDec (b : Fin (tagWidth t + supWidth e A) → Bool) : Option (Σ i, F i) :=
  if h : bitsVal (leftBits b) < t then
    ((A (e.symm ⟨_, h⟩)).dec (unpadBits _ (le_supWidth e A _) (rightBits b))).bind fun x =>
      if padBits (supWidth e A) ((A (e.symm ⟨_, h⟩)).enc x) = rightBits b then
        some ⟨e.symm ⟨_, h⟩, x⟩ else none
  else none

theorem taggedDec_of_tag (b : Fin (tagWidth t + supWidth e A) → Bool) (k : Fin t)
    (hk : bitsVal (leftBits b) = k.val) :
    taggedDec e A b =
      ((A (e.symm k)).dec (unpadBits _ (le_supWidth e A _) (rightBits b))).bind fun x =>
        if padBits (supWidth e A) ((A (e.symm k)).enc x) = rightBits b then
          some ⟨e.symm k, x⟩ else none := by
  have hlt : bitsVal (leftBits b) < t := hk ▸ k.isLt
  unfold taggedDec
  split_ifs
  have hk' : (⟨bitsVal (leftBits b), hlt⟩ : Fin t) = k := Fin.ext hk
  subst hk'
  rfl

theorem taggedDec_taggedEnc (p : Σ i, F i) : taggedDec e A (taggedEnc e A p) = some p := by
  obtain ⟨i, x⟩ := p
  have hk : bitsVal (leftBits (taggedEnc e A ⟨i, x⟩)) = (e i).val := by
    simp only [taggedEnc, leftBits_append, bitsVal_tag]
  rw [taggedDec_of_tag e A _ (e i) hk]
  simp only [taggedEnc, rightBits_append]
  have hx : ∀ (j : ι) (hj : j = i), (A j).dec (unpadBits _ (le_supWidth e A j)
      (padBits (supWidth e A) ((A i).enc x))) = some (hj ▸ x) := by
    rintro j rfl
    rw [unpadBits_padBits, (A j).dec_enc]
  rw [hx (e.symm (e i)) (e.symm_apply_apply i)]
  simp only [Option.bind_some]
  generalize_proofs h
  revert h
  generalize e.symm (e i) = j
  rintro rfl
  simp

theorem taggedEnc_of_taggedDec (b : Fin (tagWidth t + supWidth e A) → Bool) (p : Σ i, F i)
    (hb : taggedDec e A b = some p) : taggedEnc e A p = b := by
  unfold taggedDec at hb
  split_ifs at hb with h
  rcases hA : (A (e.symm ⟨_, h⟩)).dec (unpadBits _ (le_supWidth e A _) (rightBits b)) with _ | x
  · simp [hA] at hb
  · simp only [hA, Option.bind_some] at hb
    split_ifs at hb with hpad
    simp only [Option.some_inj] at hb
    subst hb
    show Fin.append (natBits (tagWidth t) (e (e.symm ⟨_, h⟩)).val) _ = b
    rw [Equiv.apply_symm_apply, hpad, natBits_bitsVal, append_leftBits_rightBits]

/-- **The tagged sum** over an enumeration `e : ι ≃ Fin t` of the summands: the tag `e i` in
`tagWidth t` binary digits, then the code of the component, then zeros up to `supWidth e A`. -/
def taggedBy : BitCode (Σ i, F i) where
  width := tagWidth t + supWidth e A
  enc := ⟨taggedEnc e A, taggedEnc_injective e A⟩
  dec := taggedDec e A
  dec_enc := taggedDec_taggedEnc e A
  enc_dec := taggedEnc_of_taggedDec e A

theorem taggedBy_width : (taggedBy e A).width = tagWidth t + supWidth e A := rfl

theorem taggedBy_enc (i : ι) (x : F i) :
    (taggedBy e A).enc ⟨i, x⟩ =
      Fin.append (natBits (tagWidth t) (e i).val) (padBits (supWidth e A) ((A i).enc x)) := rfl

end Tagged

/-- **The tagged sum over `Fin t`.** -/
abbrev tagged {t : ℕ} {F : Fin t → Type} (A : (d : Fin t) → BitCode (F d)) : BitCode (Σ d, F d) :=
  taggedBy (Equiv.refl (Fin t)) A

/-! ### The rank code -/

/-- Words of `n` bits, as the numbers below `2 ^ n` (copy of `QromOT.BatchOTq.bitsEquivFin`). -/
def rankWordEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem card_le_two_pow_clog (α : Type) [Fintype α] :
    Fintype.card α ≤ 2 ^ Nat.clog 2 (Fintype.card α) :=
  Nat.le_pow_clog Nat.one_lt_two _

/-- **The rank code**: the index of an element under `Fintype.equivFin`, in `⌈log₂ |α|⌉` bits,
decoded by the partial inverse. No circuit computes it (`Fintype.equivFin` is opaque); it is the
code of the oracle ports before B2m. -/
noncomputable def rank (α : Type) [Fintype α] : BitCode α where
  width := Nat.clog 2 (Fintype.card α)
  enc := ((Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb (card_le_two_pow_clog α))).trans
    (rankWordEquiv (Nat.clog 2 (Fintype.card α))).symm.toEmbedding
  dec := Function.partialInv
    (((Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb (card_le_two_pow_clog α))).trans
      (rankWordEquiv (Nat.clog 2 (Fintype.card α))).symm.toEmbedding)
  dec_enc a := Function.partialInv_left (Function.Embedding.injective _) a
  enc_dec b a h := ((Function.Embedding.injective _).isPartialInv a b).1 h

@[simp] theorem rank_width (α : Type) [Fintype α] :
    (rank α).width = Nat.clog 2 (Fintype.card α) := rfl

end BitCode

end Cslib.Crypto.Protocols.UC.Quantum
