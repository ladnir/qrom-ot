import QromOT.Grouped.Certified.Compile.Kernel.LinearAux.Rows

/-! # X1k2: linear word kernels for the four-way instance

Deterministic word programs, with exactness on canonical words, for the `𝔽₂`-linear operations
of the four-way party steps at `batch k`:

* `mix (P.column A j) x` (`Reads.reply` tags, `Reads.check`), `mix (P.outRow M j) x`
  (`Reads.payload`, `Reads.finish`);
* `lam P.π δ b z`, `P.π`, `P.tweak`, and the actual difference `s.difference.val + P.tweak v`;
* `correct r σ x` (round 3);
* XOR on the codes of labels, pads, messages (`bitsCode m`) and tuples of labels, and the
  masked add `u + b • v` (`Reads.check`: `y + S.bits a i • P.tweak v`).

Codes (all of W2): labels `(batch k).labCode = bitsCode (label k)`; label vectors
`labelsCode k = (bitsCode (label k)).pi (rawRows k)` (rows in order, the code of
`Sender.base` in `Sample.sendCode`); the check answer `answerCode k .check`; the tweak answer
`answerCode k .tweak`; the output seed `gridCode (n k) (n k)` (`(Wire.fields k).outSeed`); the
choice `choice (batch k)`; the sender difference `Sample.diffCode k` (without its first bit
`δ 0 = 1`); the correction `flight5 (batch k) (Wire.fields k)`; check and output indices
`checkIxCode k`, `groupCode k` (decoded by `RegevField.indexValue`).

Interface, for each operation: generic word functions in `LinearAux/*` with `*_ppt` (any input
encoding, polynomial-time projections; indices as unary naturals) and `*_exact`; and here a
`Program` in the style of `Efficiency/Honest/Primitives.lean` with `*_exact`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)
open CertifiedNetworkCodecs (choice flight5)
open HonestQPTField (Program Two Three encTwo encThree branch branch_lift)
open RegevField (indexValue indexValue_ppt indexValue_fin)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)

theorem branch_zmod2 (b : ZMod 2) : branch (word zmod2Code b) = branchBit b := by
  fin_cases b <;> rfl

/-! ## Addition -/

/-- `(u, v)`: coordinatewise XOR. -/
def add : Program Two (List Bool) encTwo encBits where
  run x := addWord x.1 x.2
  ppt := addWord_ppt (fst _ _) (snd _ _)

theorem add_exact (m : ℕ) (a b : Bits m) :
    add.run (word (bitsCode m) a, word (bitsCode m) b) = word (bitsCode m) (a + b) :=
  addWord_exact a b

theorem labAdd_exact (k : ℕ) (a b : (batch k).L) :
    add.run (word (batch k).labCode a, word (batch k).labCode b) =
      word (batch k).labCode (a + b) :=
  addWord_exact (m := label k) a b

theorem padAdd_exact (k : ℕ) (a b : (batch k).Pad) :
    add.run (word (batch k).padCode a, word (batch k).padCode b) =
      word (batch k).padCode (a + b) :=
  addWord_exact (m := n k * 2) a b

theorem msgAdd_exact (k : ℕ) (a b : (batch k).M) :
    add.run (word (Wire.fields k).message a, word (Wire.fields k).message b) =
      word (Wire.fields k).message (a + b) :=
  addWord_exact (m := n k) a b

theorem labelsAdd_exact (k : ℕ) (a b : (batch k).Row → (batch k).L) :
    add.run (word (labelsCode k) a, word (labelsCode k) b) = word (labelsCode k) (a + b) :=
  addWord_bitsPi a b

/-- `(u, b, v)`: `u + b • v`. -/
def maskAdd : Program Three (List Bool) encThree encBits where
  run x := maskAddWord x.1 (branch x.2.1) x.2.2
  ppt := by
    have x := id' (encIn := encThree)
    exact maskAddWord_ppt x.fst' (branch_lift x.snd'.fst') x.snd'.snd'

theorem maskAdd_exact (k : ℕ) (a : (batch k).L) (b : ZMod 2) (c : (batch k).L) :
    maskAdd.run (word (batch k).labCode a, word zmod2Code b, word (batch k).labCode c) =
      word (batch k).labCode (a + b • c) := by
  change maskAddWord _ (branch (word zmod2Code b)) _ = _
  rw [branch_zmod2]
  exact maskAddWord_exact (m := label k) a b c

/-! ## Public bit, slot label, tweak and difference -/

/-- `z ↦ π z` as a `zmod2Code` word. -/
def parity : Program (List Bool) (List Bool) encBits encBits where
  run := piWord
  ppt := piWord_ppt id'

theorem parity_exact (k : ℕ) (z : (batch k).L) :
    parity.run (word (batch k).labCode z) = word zmod2Code ((batch k).π z) :=
  piWord_exact k z

/-- `(δ, b, z)`: `lam P.π δ b z`. -/
def lam : Program Three (List Bool) encThree encBits where
  run x := lamWord x.1 (branch x.2.1) x.2.2
  ppt := by
    have x := id' (encIn := encThree)
    exact lamWord_ppt x.fst' (branch_lift x.snd'.fst') x.snd'.snd'

theorem lam_exact (k : ℕ) (δ : (batch k).L) (b : ZMod 2) (z : (batch k).L) :
    lam.run (word (batch k).labCode δ, word zmod2Code b, word (batch k).labCode z) =
      word (batch k).labCode (QromOT.BatchOT.lam (batch k).π δ b z) := by
  change lamWord _ (branch (word zmod2Code b)) _ = _
  rw [branch_zmod2]
  exact lamWord_exact k δ b z

/-- The tweak answer to the label `P.tweak v`. -/
def tweak : Program (List Bool) (List Bool) encBits encBits where
  run := tweakWord
  ppt := tweakWord_ppt id'

theorem tweak_exact (k : ℕ) (v : (batch k).TweakVal) :
    tweak.run (word (answerCode k .tweak) v) = word (batch k).labCode ((batch k).tweak v) :=
  tweakWord_exact k v

/-- `(difference code, tweak answer)`: `s.difference.val + P.tweak v`. -/
def delta : Program Two (List Bool) encTwo encBits where
  run x := deltaWord x.1 x.2
  ppt := deltaWord_ppt (fst _ _) (snd _ _)

theorem delta_exact (k : ℕ) (δ : {δ : (batch k).L // (batch k).π δ = 1})
    (v : (batch k).TweakVal) :
    delta.run (word (Sample.diffCode k) δ, word (answerCode k .tweak) v) =
      word (batch k).labCode (δ.1 + (batch k).tweak v) :=
  deltaWord_exact k δ v

/-- The label of the sender's difference from its code. -/
def difference : Program (List Bool) (List Bool) encBits encBits where
  run := diffWord
  ppt := diffWord_ppt id'

theorem difference_exact (k : ℕ) (δ : {δ : (batch k).L // (batch k).π δ = 1}) :
    difference.run (word (Sample.diffCode k) δ) = word (batch k).labCode δ.1 :=
  diffWord_exact k δ

/-! ## Combined labels and the correction -/

/-- `(k, (check answer, check index, label vector))`: `mix (P.column A j) x`. -/
def column : Program (ℕ × Three) (List Bool) (encProd encUnary encThree) encBits where
  run x := colMixWord x.1 x.2.1 (indexValue (count x.1) x.2.2.1) x.2.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encThree)
    exact colMixWord_ppt x.fst' x.snd'.fst' (indexValue_ppt (count_ppt.comp x.fst') x.snd'.snd'.fst')
      x.snd'.snd'.snd'

theorem column_exact (k : ℕ) (A : (batch k).CheckVal) (j : (batch k).Check)
    (x : (batch k).Row → (batch k).L) :
    column.run (k, word (answerCode k .check) A, word (checkIxCode k) j, word (labelsCode k) x) =
      word (batch k).labCode (mix ((batch k).column A j) x) := by
  have hj : indexValue (count k) (word (checkIxCode k) j) = j.val := indexValue_fin _ _ _ j
  change colMixWord k _ (indexValue (count k) (word (checkIxCode k) j)) _ = _
  rw [hj]
  exact colMixWord_exact k A j x

/-- `(k, (output seed, output index, label vector))`: `mix (P.outRow M j) x`. -/
def outRow : Program (ℕ × Three) (List Bool) (encProd encUnary encThree) encBits where
  run x := outMixWord x.1 x.2.1 (indexValue (n x.1) x.2.2.1) x.2.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encThree)
    exact outMixWord_ppt x.fst' x.snd'.fst' (indexValue_ppt (n_ppt.comp x.fst') x.snd'.snd'.fst')
      x.snd'.snd'.snd'

theorem outRow_exact (k : ℕ) (M : (batch k).OutSeed) (j : Fin (batch k).n)
    (x : (batch k).Row → (batch k).L) :
    outRow.run (k, word (gridCode (n k) (n k)) M, word (groupCode k) j, word (labelsCode k) x) =
      word (batch k).labCode (mix ((batch k).outRow M j) x) := by
  have hj : indexValue (n k) (word (groupCode k) j) = j.val := indexValue_fin _ _ _ j
  change outMixWord k _ (indexValue (n k) (word (groupCode k) j)) _ = _
  rw [hj]
  exact outMixWord_exact k M j x

/-- `(k, (output seed, choice, label vector))`: `correct r σ x`. -/
def correct : Program (ℕ × Three) (List Bool) (encProd encUnary encThree) encBits where
  run x := correctWord x.1 x.2.1 x.2.2.1 x.2.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encThree)
    exact correctWord_ppt x.fst' x.snd'.fst' x.snd'.snd'.fst' x.snd'.snd'.snd'

theorem correct_exact (k : ℕ) (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) :
    correct.run (k, word (gridCode (n k) (n k)) r.matrix, word (choice (batch k)) σ,
        word (labelsCode k) x) =
      word (flight5 (batch k) (Wire.fields k)) (Shape.correct r σ x) :=
  correctWord_exact k r σ x

end QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord
