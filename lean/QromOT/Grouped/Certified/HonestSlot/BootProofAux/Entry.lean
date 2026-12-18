import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Bank
import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Key
import QromOT.Grouped.Certified.Context.Eval

/-! # X5b (entry): the words of one boot patch entry

The boot patch (`honestPatch`, `tapePatch`, `patchEntries`) has one outer and one inner entry per
bank index `(g, a)` and one matrix entry per group. Word kernels for their setup entry words, from
the tape's columns, receiver, first packet and masks words and the challenge word; exactness at
fixed `k` (the group `g` and branch `a` as words `groupAt`/`digitAt`).

* `entryWord d k iw vw`: the setup entry from the input and value words (`entryWord_eq`).
* `keyW`: the key column `K (g, a)` of the patch (`keyW_exact`): the swapped column, or the
  challenge key at the chosen branch.
* `outerEntryW`, `innerEntryW`, `matrixEntryW` and their exactness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit)
open Cslib.BitString (listRow)
open QromOT.BatchOT.Global.RegevField (emit)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi branchIndex branchIndex_ppt
  branches_block viewWord viewWord_ppt viewWord_snd bits_width')
open FourWay.LinearWord (addWord addWord_ppt addWord_exact)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open FS.Seeded FS.Growing Gate HonestSlotMachine SenderMachine TapeCode BodyAux
open Wire (word_transfer)

/-! ### Entry words -/

/-- **A setup entry word** from the input word `iw` and the value word `vw` of purpose `d`. -/
def entryWord (d : Purpose) (k : ℕ) (iw vw : List Bool) : List Bool :=
  @addressOf Unit formatSession () d (k, iw) ++
    (vw ++ List.replicate (answerSize k - (answerCode k d).width) false)

theorem entryWord_eq (d : Purpose) (k : ℕ) (x : (shape k).Input d) (v : (shape k).Answer d) :
    entryWord d k (word (inputCode k d) x) (word (answerCode k d) v) = setupEntry k ⟨⟨d, x⟩, v⟩ := by
  rw [setupEntry_eq, answer_valueWord, ← addressOf_fetchWord]
  rfl

theorem entryWord_ppt (d : Purpose) {I : Type} {e : I ↪ List Bool} {k : I → ℕ}
    {iw vw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hiw : ComputableInPolyTime iw e encBits) (hvw : ComputableInPolyTime vw e encBits) :
    ComputableInPolyTime (fun x => entryWord d (k x) (iw x) (vw x)) e encBits :=
  bitsAppend ((fetchAddress_ppt d).comp (hk.prod hiw)) (bitsAppend hvw
    ((bitsReplicate false).comp (unary_sub' (answerSize_ppt.comp hk) ((answerWidth d).comp hk))))

/-! ### Blocks of a prefix -/

theorem blockWord_append_left (w i : ℕ) (A B : List Bool) (h : w * i + w ≤ A.length) :
    blockWord w i (A ++ B) = blockWord w i A := by
  unfold blockWord
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-! ### Branches -/

/-- The word of the honest slot `a₀ = (shape k).bits.symm 0`. -/
abbrev zeroDigit : List Bool := [false, false]

theorem word_zero (k : ℕ) : word digitCode ((shape k).bits.symm 0) = zeroDigit := by
  rw [FourWay.LayoutKernel.digit_word]
  rfl

theorem digit_inj {a b : Layout.Digit} : word digitCode a = word digitCode b ↔ a = b :=
  (word digitCode).injective.eq_iff

/-- The swap `Equiv.swap a₀ c a` on branch words. -/
def swapW (cw aw : List Bool) : List Bool :=
  if aw = zeroDigit then cw else if aw = cw then zeroDigit else aw

theorem swapW_word (k : ℕ) (c a : Layout.Digit) :
    swapW (word digitCode c) (word digitCode a) =
      word digitCode (Equiv.swap ((shape k).bits.symm 0) c a) := by
  rw [Equiv.swap_apply_def, swapW, ← word_zero k]
  by_cases h1 : a = (shape k).bits.symm 0
  · rw [if_pos (congrArg (word digitCode) h1), if_pos h1]
  · rw [if_neg (fun e => h1 (digit_inj.mp e)), if_neg h1]
    by_cases h2 : a = c
    · rw [if_pos (congrArg (word digitCode) h2), if_pos h2]
    · rw [if_neg (fun e => h2 (digit_inj.mp e)), if_neg h2]

/-! ### The key column of the patch -/

/-- The chosen branch of group `g`, from the receiver word. -/
def choiceW (k : ℕ) (rw : List Bool) (g : ℕ) : List Bool := blockWord 2 g (rw.take (2 * n k))

theorem choiceW_exact (k : ℕ) (r : (shape k).Receiver) (g : Fin (n k)) :
    choiceW k (word (receiverCode k) r) g = word digitCode (r.choice g) := by
  have h : word (receiverCode k) r = word ((bitsCode 2).pi (n k)) r.choice ++
      word (((bitsCode (kcSize k)).pi (n k)).prod (((bitsCode (n k * 2)).pi (n k)).prod
        (((bitsCode (n k * 2)).pi (n k)).prod (gridCode (n k) (n k))))) (r.key, r.z, r.l, r.matrix) :=
    word_prod _ _ _
  have hl : (word ((bitsCode 2).pi (n k)) r.choice).length = 2 * n k := by
    rw [length_word, BitCode.pi_width, bits_width']
    ring
  rw [choiceW, h, List.take_left' hl]
  exact block_pi (bitsCode 2) r.choice g

/-- The column key of branch word `bw` at group `g`, from the columns word. -/
def colKeyW (k : ℕ) (cl : List Bool) (g : ℕ) (bw : List Bool) : List Bool :=
  blockWord (keySize k) g (blockWord (n k * keySize k) (branchIndex bw) cl)

theorem colKeyW_exact (k : ℕ) (x : (shape k).A → Switch.Column (shape k)) (g : Fin (n k))
    (b : Layout.Digit) :
    colKeyW k (word (columnsCode k) x) g (word digitCode b) = word (bitsCode (keySize k)) (x b g) := by
  have h1 := branches_block ((bitsCode (keySize k)).pi (n k)) x b
  rw [BitCode.pi_width, bits_width'] at h1
  have h2 := block_pi (bitsCode (keySize k)) (x b) g
  rw [bits_width'] at h2
  exact (congrArg (blockWord (keySize k) g) h1).trans h2

/-- The challenge key of group `g`, from the challenge word. -/
def chKeyW (k : ℕ) (cw : List Bool) (g : ℕ) : List Bool :=
  normWord (keySize k) ((listRow (rowSize k) g cw).drop (aSize k))

/-- The challenge matrix of group `g`, from the challenge word. -/
def chMatW (k : ℕ) (cw : List Bool) (g : ℕ) : List Bool :=
  normWord (aSize k) (listRow (rowSize k) g cw)

theorem chKeyW_exact (k : ℕ) (cw : List Bool) (g : Fin (n k)) :
    chKeyW k cw g = word (bitsCode (keySize k)) ((challengeOf k cw).2 g) := by
  rw [chKeyW, normWord]
  refine FourWay.LayoutKernel.emit_eq_word _ _ _ fun t => ?_
  change _ = branchBit (bitBranch _)
  rw [FS.Asym.Narrow.Overlay.Sender.Delivery.branchBit_bitBranch, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem chMatW_exact (k : ℕ) (cw : List Bool) (g : Fin (n k)) :
    chMatW k cw g = word (bitsCode (aSize k)) ((challengeOf k cw).1 g) := by
  rw [chMatW, normWord]
  refine FourWay.LayoutKernel.emit_eq_word _ _ _ fun t => ?_
  change _ = branchBit (bitBranch _)
  rw [FS.Asym.Narrow.Overlay.Sender.Delivery.branchBit_bitBranch]

/-- **The key column of the patch** at group `g` and branch word `aw`: the challenge key at the
chosen branch, else the column of the swapped branch. -/
def keyW (k : ℕ) (cl rw cw : List Bool) (g : ℕ) (aw : List Bool) : List Bool :=
  if swapW (choiceW k rw g) aw = zeroDigit then chKeyW k cw g
  else colKeyW k cl g (swapW (choiceW k rw g) aw)

/-- The key column of the honest patch (`tapePatch` at `a₀`, no hybrid column). -/
abbrev patchKeys (k : ℕ) (x : (shape k).A → Switch.Column (shape k))
    (co : (shape k).A → Switch.Coin (shape k)) (r : (shape k).Receiver)
    (ch : Switch.Challenge (shape k)) : (shape k).Keys :=
  Switch.permute (shape k) r.choice ((shape k).bits.symm 0)
    (Function.update (Switch.columns (S := shape k) ch.1 ∅ x co) ((shape k).bits.symm 0) ch.2)

theorem keyW_exact (k : ℕ) (x : (shape k).A → Switch.Column (shape k))
    (co : (shape k).A → Switch.Coin (shape k)) (r : (shape k).Receiver) (cw : List Bool)
    (g : Fin (n k)) (a : Layout.Digit) :
    keyW k (word (columnsCode k) x) (word (receiverCode k) r) cw g (word digitCode a) =
      word (bitsCode (keySize k)) (patchKeys k x co r (challengeOf k cw) (g, a)) := by
  rw [keyW, choiceW_exact, swapW_word k]
  change _ = word (bitsCode (keySize k)) (Function.update (Switch.columns (S := shape k)
    (challengeOf k cw).1 ∅ x co) ((shape k).bits.symm 0) (challengeOf k cw).2
      (Equiv.swap ((shape k).bits.symm 0) (r.choice g) a) g)
  by_cases h : Equiv.swap ((shape k).bits.symm 0) (r.choice g) a = (shape k).bits.symm 0
  · rw [if_pos (by rw [h, word_zero]), h, Function.update_self, chKeyW_exact]
  · rw [if_neg (fun e => h (digit_inj.mp (e.trans (word_zero k).symm))),
      Function.update_of_ne h, colKeyW_exact]
    simp [Switch.columns]

/-! ### The three entries -/

theorem sub_eq_add_comm {m : ℕ} (a b : Bits m) : a - b = b + a := by
  funext i
  change a i - b i = b i + a i
  generalize a i = x
  generalize b i = y
  revert x y
  decide

/-- The mask of index `(g, a)`, from the masks word. -/
def zW (k : ℕ) (mw : List Bool) (g : ℕ) (dw : List Bool) : List Bool :=
  blockWord (n k * 2) (branchIndex dw) (blockWord (4 * (n k * 2)) g mw)

theorem zW_exact (k : ℕ) (z : (shape k).Masks) (g : Fin (n k)) (a : Layout.Digit) :
    zW k (word (masksCode k) z) g (word digitCode a) = word (bitsCode (n k * 2)) (z (g, a)) := by
  have h1 := block_pi (Wire.branches (bitsCode (n k * 2))) (Equiv.curry _ _ _ z) g
  have h2 := branches_block (bitsCode (n k * 2)) (Equiv.curry _ _ _ z g) a
  rw [Wire.branches_width, bits_width'] at h1
  rw [bits_width'] at h2
  exact (congrArg (blockWord (n k * 2) (branchIndex (word digitCode a))) h1).trans h2

/-- The group word at loop position `j`. -/
abbrev gwAt (k j : ℕ) : List Bool := word (groupCode k) (groupAt k j)

/-- The branch word at loop position `j`. -/
abbrev dwAt (j : ℕ) : List Bool := word digitCode (digitAt j)

/-- **The outer entry** of index `(j, j')`: input `(g, a, z (g, a))`, value `K (g, a) - (kf g).1`. -/
def outerEntryW (k : ℕ) (kw cl rw mw cw : List Bool) (j j' : ℕ) : List Bool :=
  entryWord .outer k (gwAt k j ++ (dwAt j' ++ zW k mw j (dwAt j')))
    (keyOutWord k kw (gwAt k j) (keyW k cl rw cw j (dwAt j')))

/-- **The inner entry** of index `(j, j')`: input `(g, a, layout.inner (kf g) a)`, value
`z (g, a) - mask kf (g, a)`. -/
def innerEntryW (k : ℕ) (kw mw : List Bool) (j j' : ℕ) : List Bool :=
  entryWord .inner k (innerInWord k kw (gwAt k j) (dwAt j'))
    (addWord ((viewWord (k, dwAt j', (packetWord k kw (gwAt k j)).drop (keySize k))).drop
      (n k * 2)) (zW k mw j (dwAt j')))

/-- **The matrix entry** of group `j`: input `g`, value `ch.1 g`. -/
def matrixEntryW (k : ℕ) (cw : List Bool) (j : ℕ) : List Bool :=
  entryWord .matrix k (gwAt k j) (chMatW k cw j)

theorem gwAt_val (k : ℕ) (g : Fin (n k)) : gwAt k g = word (groupCode k) g := by
  rw [gwAt, groupAt, clampFin_val]

theorem dwAt_val (a : Layout.Digit) : dwAt (digitEquiv a) = word digitCode a := by
  have h : digitAt (digitEquiv a) = a := by
    unfold digitAt
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (Nat.mod_eq_of_lt (digitEquiv a).isLt)
  rw [dwAt, h]

variable {Sid : Type} [Global.Session Sid]

theorem outerEntryW_exact (k : ℕ) (kf : (shape k).First) (x : (shape k).A → Switch.Column (shape k))
    (co : (shape k).A → Switch.Coin (shape k)) (r : (shape k).Receiver) (z : (shape k).Masks)
    (cw : List Bool) (g : Fin (n k)) (a : Layout.Digit) :
    outerEntryW k (word (Wire.first k) kf) (word (columnsCode k) x) (word (receiverCode k) r)
        (word (masksCode k) z) cw g (digitEquiv a) =
      setupEntry k ⟨(outerBank z).cell (g, a), ((outerBank z).code (g, a)).symm
        ((prescribe kf z (patchKeys k x co r (challengeOf k cw))).2 (g, a))⟩ := by
  rw [outerEntryW, gwAt_val, dwAt_val, zW_exact, keyW_exact k x co r cw g a, keyOutWord_exact]
  have hi : word (groupCode k) g ++ (word digitCode a ++ word (bitsCode (n k * 2)) (z (g, a))) =
      word (inputCode k .outer) (g, a, z (g, a)) :=
    ((word_prod (groupCode k) (digitCode.prod (bitsCode (n k * 2))) (g, a, z (g, a))).trans
      (congrArg (word (groupCode k) g ++ ·) (word_prod digitCode (bitsCode (n k * 2))
        (a, z (g, a))))).symm
  rw [hi, ← sub_eq_add_comm]
  exact entryWord_eq .outer k (g, a, z (g, a)) _

theorem innerEntryW_exact (k : ℕ) (kf : (shape k).First) (z : (shape k).Masks)
    (g : Fin (n k)) (a : Layout.Digit) (K : (shape k).Keys) :
    innerEntryW k (word (Wire.first k) kf) (word (masksCode k) z) g (digitEquiv a) =
      setupEntry k ⟨(innerBank kf).cell (g, a), ((innerBank kf).code (g, a)).symm
        ((prescribe kf z K).1 (g, a))⟩ := by
  rw [innerEntryW, gwAt_val, dwAt_val, zW_exact, innerInWord_exact, packetWord_exact, packet_data,
    viewWord_snd]
  have h := addWord_exact (m := n k * 2) (((shape k).layout.view a (kf g).2).2) (z (g, a))
  refine (congrArg (entryWord .inner k
    (word (inputCode k .inner) (g, a, (shape k).layout.inner (kf g) a))) h).trans ?_
  rw [← sub_eq_add_comm]
  exact entryWord_eq .inner k (g, a, (shape k).layout.inner (kf g) a) _

theorem matrixEntryW_exact (k : ℕ) (cw : List Bool) (g : Fin (n k)) :
    matrixEntryW k cw g = setupEntry k ⟨(shape k).matrices.cell g,
      ((shape k).matrices.code g).symm ((challengeOf k cw).1 g)⟩ := by
  rw [matrixEntryW, gwAt_val, chMatW_exact]
  exact entryWord_eq .matrix k g _

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
