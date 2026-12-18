import QromOT.Grouped.Certified.Compile.Kernel.LayoutAux.Index

/-! # X1k3: layout and codec kernels of `shape k`

Uniform word programs (`HonestQPTField.Program`), with exactness on the W2 codes, for the
layout and codec operations of the four-way shape `S = shape k`:

| operation | program | exactness |
|---|---|---|
| `S.layout.view a`, `(S.layout.view a).symm` | `viewProgram` | `viewProgram_exact`, `viewProgram_symm_exact` |
| `S.layout.inner p a` | `innerProgram` | `innerProgram_exact` |
| block of branch `a` in `Wire.branches c`, `digitFun c` | `branchProgram` | `branchProgram_branches`, `branchProgram_digitFun` |
| `fun j => S.bits a j • δ` | `scaleProgram` | `scaleProgram_exact` |
| `fun j => base (S.coord (i, j))` | `rowsProgram` | `rowsProgram_exact` |
| `S.codec.pack J s m` | `packProgram` | `packProgram_exact` |
| `S.codec.unpack J s w` | `unpackProgram` | `unpackProgram_exact` |
| `LocalCodec.input r`, `LocalCodec.output s` | `someProgram` | `input_word`, `output_word` |

`S.tail`, `S.tail.symm`, `S.bits` and the regrouping by `S.coord` do not move any bit; they need
no program (`tail_word`, `tail_symm_word`, `bits_getD`, `coord_word`, `coord_symm_word`).
`readPad_input` and `readPad_output` rewrite `Reads.readPad` at the masked codec into one
`.pad` fetch.

Words. A branch has the word of `digitCode`, a packet the word of `Wire.packet k`, a label the
word of `(batch k).labCode`, a label pair (the codec extra, a `.pad` answer) the word of
`(batch k).labCode.pi 2`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (option)
open QromOT.BatchOT.Global.CertifiedFixedCodec (senderOptionSome)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open QromOT.BatchOT.Global.HonestQPTField (Program Two Three encTwo encThree)
open QromOT.BatchOT.FS.Growing

/-! ### The view -/

def viewProgram : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits :=
  ⟨viewWord, viewWord_ppt⟩

/-- Input `(k, branch word, data word)`. -/
theorem viewProgram_exact (k : ℕ) (a : Layout.Digit) (d : (shape k).D) :
    viewProgram.run (k, word digitCode a, word (dataCode k) d) =
      word (padsCode k) ((shape k).layout.view a d) :=
  viewWord_exact k a d

/-- Input `(k, branch word, pads word)`. -/
theorem viewProgram_symm_exact (k : ℕ) (a : Layout.Digit) (p : (batch k).Pad × (batch k).Pad) :
    viewProgram.run (k, word digitCode a, word (padsCode k) p) =
      word (dataCode k) (((shape k).layout.view a).symm p) :=
  viewWord_symm_exact k a p

/-- The view word splits into the two pads. -/
theorem view_word_split (k : ℕ) (a : Layout.Digit) (d : (shape k).D) :
    word (padsCode k) ((shape k).layout.view a d) =
      word (batch k).padCode ((shape k).layout.view a d).1 ++
        word (batch k).padCode ((shape k).layout.view a d).2 :=
  word_prod _ _ _

/-- The first pad of the view is the prefix of the view word. -/
theorem viewWord_fst (k : ℕ) (a : Layout.Digit) (d : (shape k).D) :
    (viewWord (k, word digitCode a, word (dataCode k) d)).take (n k * 2) =
      word (batch k).padCode ((shape k).layout.view a d).1 := by
  rw [viewWord_exact, view_word_split]
  exact List.take_left' (by rw [length_word]; exact pad_width k)

/-- The second pad of the view is the suffix of the view word. -/
theorem viewWord_snd (k : ℕ) (a : Layout.Digit) (d : (shape k).D) :
    (viewWord (k, word digitCode a, word (dataCode k) d)).drop (n k * 2) =
      word (batch k).padCode ((shape k).layout.view a d).2 := by
  rw [viewWord_exact, view_word_split]
  exact List.drop_left' (by rw [length_word]; exact pad_width k)

/-! ### The inner address -/

/-- `S.layout.inner p a`: the key of `p` and the first pad of the view. Input
`(k, branch word, packet word)`. -/
def innerWord (x : ℕ × List Bool × List Bool) : List Bool :=
  x.2.2.take (keySize x.1) ++
    (viewWord (x.1, x.2.1, x.2.2.drop (keySize x.1))).take (n x.1 * 2)

theorem innerWord_ppt : ComputableInPolyTime innerWord (encProd encUnary encTwo) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  have hs := keySize_ppt.comp hk
  exact bitsAppend (bitsTakeWithInput hx.snd' hs)
    (bitsTakeWithInput (viewWord_ppt.comp (hk.prod (hx.fst'.prod (bitsDropWithInput hx.snd' hs))))
      (unary_mul' (n_ppt.comp hk) (const 2)))

def innerProgram : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits :=
  ⟨innerWord, innerWord_ppt⟩

/-- **Exactness of the inner address.** -/
theorem innerProgram_exact (k : ℕ) (p : Layout.Packet (batch k).Key (shape k).D)
    (a : Layout.Digit) :
    innerProgram.run (k, word digitCode a, word (Wire.packet k) p) =
      word ((batch k).keyCode.prod (batch k).padCode) ((shape k).layout.inner p a) := by
  obtain ⟨key, d⟩ := p
  change innerWord (k, word digitCode a, word ((bitsCode (keySize k)).prod (dataCode k)) (key, d)) =
    word ((bitsCode (keySize k)).prod (bitsCode (n k * 2)))
      (key, ((shape k).layout.view a d).1)
  rw [word_prod, word_prod]
  unfold innerWord
  dsimp only
  have hk : (word (bitsCode (keySize k)) key).length = keySize k := by
    rw [length_word, bits_width']
  rw [List.take_left' hk, List.drop_left' hk, viewWord_fst]
  rfl

/-! ### Branch blocks -/

/-- The block of a branch in a tuple over the four branches. Input
`(block width, branch word, tuple word)`. -/
def branchWord (x : ℕ × List Bool × List Bool) : List Bool :=
  blockWord x.1 (branchIndex x.2.1) x.2.2

theorem branchWord_ppt : ComputableInPolyTime branchWord (encProd encUnary encTwo) encBits := by
  have hw := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  exact blockWord_ppt hw (branchIndex_ppt hx.fst') hx.snd'

def branchProgram : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits :=
  ⟨branchWord, branchWord_ppt⟩

theorem branchProgram_branches {X : Type} (c : BitCode X) (f : Layout.Digit → X)
    (a : Layout.Digit) :
    branchProgram.run (c.width, word digitCode a, word (Wire.branches c) f) = word c (f a) :=
  branches_block c f a

theorem branchProgram_digitFun {X : Type} (c : BitCode X) (f : Layout.Digit → X)
    (a : Layout.Digit) :
    branchProgram.run (c.width, word digitCode a, word (digitFun c) f) = word c (f a) :=
  digitFun_block c f a

/-! ### Bits and coordinates -/

def scaleProgram : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits :=
  ⟨scaleWord, scaleWord_ppt⟩

/-- Input `(k, branch word, label word)`. -/
theorem scaleProgram_exact (k : ℕ) (a : Layout.Digit) (δ : (batch k).L) :
    scaleProgram.run (k, word digitCode a, word (batch k).labCode δ) =
      word ((batch k).labCode.pi 2) (fun j => (shape k).bits a j • δ) :=
  scaleWord_exact k a δ

def rowsProgram : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits :=
  ⟨rowsWord, rowsWord_ppt⟩

/-- Input `(k, row labels word, group word)`. -/
theorem rowsProgram_exact (k : ℕ) (base : (batch k).Row → (batch k).L) (i : Fin (n k)) :
    rowsProgram.run (k, word ((batch k).labCode.pi (rawRows k)) base, word (groupCode k) i) =
      word ((batch k).labCode.pi 2) (fun j => base ((shape k).coord (i, j))) :=
  rowsWord_exact k base i

/-! ### The masked codec -/

theorem pack_apply (k : ℕ) (J : (batch k).L → Fin 2 → (batch k).L) (s : (batch k).L)
    (m : Fin 2 → (batch k).L) : (shape k).codec.pack J s m = (s, m + J s) := rfl

theorem unpack_apply (k : ℕ) (J : (batch k).L → Fin 2 → (batch k).L) (s : (batch k).L)
    (w : Fin 2 → (batch k).L) : (shape k).codec.unpack J s w = w + J s := rfl

theorem labels_add (k : ℕ) (u v : Fin 2 → (batch k).L) :
    xorWord (2 * label k) (word ((batch k).labCode.pi 2) u) (word ((batch k).labCode.pi 2) v) =
      word ((batch k).labCode.pi 2) (u + v) :=
  xorWord_grid (N := 2) (m := label k) u v

/-- `S.codec.pack J s m = (s, m + J s)`. Input `(k, s, J s, m)` as words. -/
def packWord (x : ℕ × List Bool × List Bool × List Bool) : List Bool :=
  x.2.1 ++ xorWord (2 * label x.1) x.2.2.2 x.2.2.1

theorem packWord_ppt : ComputableInPolyTime packWord (encProd encUnary encThree) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encThree
  have hx := ComputableInPolyTime.snd encUnary encThree
  exact bitsAppend hx.fst'
    (xorWord_ppt (unary_mul' (const 2) (label_ppt.comp hk)) hx.snd'.snd' hx.snd'.fst')

def packProgram : Program (ℕ × Three) (List Bool) (encProd encUnary encThree) encBits :=
  ⟨packWord, packWord_ppt⟩

/-- **Exactness of the masked pack.** -/
theorem packProgram_exact (k : ℕ) (J : (batch k).L → Fin 2 → (batch k).L) (s : (batch k).L)
    (m : Fin 2 → (batch k).L) :
    packProgram.run (k, word (batch k).labCode s, word ((batch k).labCode.pi 2) (J s),
        word ((batch k).labCode.pi 2) m) =
      word ((batch k).labCode.prod ((batch k).labCode.pi 2)) ((shape k).codec.pack J s m) := by
  rw [pack_apply, word_prod]
  change word (batch k).labCode s ++ xorWord (2 * label k) (word ((batch k).labCode.pi 2) m)
    (word ((batch k).labCode.pi 2) (J s)) = _
  rw [labels_add]

/-- `S.codec.unpack J s w = w + J s`. Input `(k, J s, w)` as words. -/
def unpackWord (x : ℕ × List Bool × List Bool) : List Bool :=
  xorWord (2 * label x.1) x.2.2 x.2.1

theorem unpackWord_ppt : ComputableInPolyTime unpackWord (encProd encUnary encTwo) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  exact xorWord_ppt (unary_mul' (const 2) (label_ppt.comp hk)) hx.snd' hx.fst'

def unpackProgram : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits :=
  ⟨unpackWord, unpackWord_ppt⟩

/-- **Exactness of the masked unpack.** -/
theorem unpackProgram_exact (k : ℕ) (J : (batch k).L → Fin 2 → (batch k).L) (s : (batch k).L)
    (w : Fin 2 → (batch k).L) :
    unpackProgram.run (k, word ((batch k).labCode.pi 2) (J s), word ((batch k).labCode.pi 2) w) =
      word ((batch k).labCode.pi 2) ((shape k).codec.unpack J s w) := by
  rw [unpack_apply]
  exact labels_add k w (J s)

/-! ### The local codec -/

/-- `some` on words of the `option` code. -/
def someWord (w : List Bool) : List Bool := true :: w

theorem someWord_ppt : ComputableInPolyTime someWord encBits encBits :=
  bitsCons (const true) id'

def someProgram : Program (List Bool) (List Bool) encBits encBits := ⟨someWord, someWord_ppt⟩

theorem input_apply (k : ℕ) (r : (batch k).L) :
    LocalCodec.input (c := (shape k).codec) r = some r := rfl

theorem output_apply (k : ℕ) (s : (batch k).L) :
    LocalCodec.output (c := (shape k).codec) s = some s := rfl

/-- **The local codec input** of the masked codec on words. -/
theorem input_word (k : ℕ) (r : (batch k).L) :
    someProgram.run (word (batch k).labCode r) =
      word (option (batch k).labCode) (LocalCodec.input (c := (shape k).codec) r) := by
  rw [input_apply]
  exact (senderOptionSome _ r).symm

/-- **The local codec output** of the masked codec on words. -/
theorem output_word (k : ℕ) (s : (batch k).L) :
    someProgram.run (word (batch k).labCode s) =
      word (option (batch k).labCode) (LocalCodec.output (c := (shape k).codec) s) := by
  rw [output_apply]
  exact (senderOptionSome _ s).symm

/-- **`readPad` at the masked codec** is one `.pad` fetch. -/
theorem readPad_some (k : ℕ) (i : Fin (n k)) (a : Layout.Digit) (s : (batch k).L) :
    Reads.readPad (S := shape k) i a (some s) =
      (fun m _ => m) <$> Reads.fetch (shape k) .pad (i, a, s) := by
  rw [map_eq_bind_pure_comp]
  rfl

theorem readPad_input (k : ℕ) (i : Fin (n k)) (a : Layout.Digit) (r : (batch k).L) :
    Reads.readPad (S := shape k) i a (LocalCodec.input (c := (shape k).codec) r) =
      (fun m _ => m) <$> Reads.fetch (shape k) .pad (i, a, r) :=
  readPad_some k i a r

theorem readPad_output (k : ℕ) (i : Fin (n k)) (a : Layout.Digit) (s : (batch k).L) :
    Reads.readPad (S := shape k) i a (LocalCodec.output (c := (shape k).codec) s) =
      (fun m _ => m) <$> Reads.fetch (shape k) .pad (i, a, s) :=
  readPad_some k i a s

end QromOT.BatchOT.Grouped.Lattice.FourWay.LayoutKernel
