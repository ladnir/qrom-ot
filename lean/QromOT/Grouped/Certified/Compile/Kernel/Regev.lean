import QromOT.Regev.Encoding.Kernel
import QromOT.Grouped.Certified.Sample.Kernel
import QromOT.Grouped.Certified.Codes.Answer

/-! # X1k1: lattice word kernels for the four-way instance

Deterministic word programs, with exactness on canonical words, for the lattice primitives of
`batch k`: `pubKey`, `encrypt` (one head and two bodies), `dec` and `formatValid`. The words are
the codes of W2: the matrix and shared answers use `answerCode k .matrix`, `answerCode k .shared`
(`Codes/Answer.lean`); keys, labels, offsets and ciphertexts use the codes of `batch k`
(`keyCode`, `labCode`, `offsetCode`, `rowCtCode`, which `Codes/WireFields.lean` reuses); the key
and encryption coins use `bitsCode (kcSize k)` and `bitsCode (ecSize k)`.

The kernels reuse the bit programs `FS.Growing.Regev.pub/head/body/dec` (and their `*_ppt`)
through `RegevField.emit`; they do not go through the binary `mainWord`.

**Row count.** `batch k` uses the same row algorithms `FS.Growing.Regev.scheme` as the binary
family. None of the bit programs reads the number of OT rows. The only binary size inside the
kernel is `Kernel.setup`, which pads the matrix code with zeros up to the binary answer width
`answers k` (which contains `rows k`, `checks k`); the bit programs only read its first `aSize k`
bits. The padding is `Sample.setupWord` of X2a (`Sample/Kernel.lean`), reused here; it is a
polynomial-time append and depends on no four-way row count.

**Relation to X2a.** `Sample/Kernel.lean` gives fixed-arity programs `pubRun`, `encRun`, `decRun`
on the plain field words. This file adds: the generic `*Word_ppt` lemmas (any input encoding,
any polynomial-time projections), the separate `head`/`body` kernels, `formatValid`, statements
on the W2 answer codes, and the `Program` structures. The bridges `pubKey_run`, `encrypt_run`,
`dec_run` show the programs here compute the same words as `pubRun`, `encRun`, `decRun`.

Interface, for each primitive `p`: a generic word function `pWord` with `pWord_ppt` (for any input
encoding and polynomial-time argument projections) and `pWord_exact` (agreement on canonical
words); and a `Program` in the style of `Efficiency/Honest/Primitives.lean` (`p`, `p_exact`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.RegevWord

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape FS.Growing FS.Asym.Narrow.BinaryWords
open QromOT.BatchOT.Global
open CertifiedPartyUniform
open CertifiedNetworkPorts (word)
open HonestQPTField (Program Two Four Five Six encTwo encFour encFive encSix encSized branch
  branch_lift)
open RegevField (emit emit_ppt emit_word takeTwo dropTwo)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)

/-! ## The matrix setup word (X2a) -/

open Sample (setupWord setupWord_ppt)

theorem setupWord_exact (k : ℕ) (a : Bits (aSize k)) :
    setupWord k (word (bitsCode (aSize k)) a) = Kernel.setup k a :=
  Sample.setupWord_eq k a

/-- Coins are read through their natural number (`Kernel.coin`). -/
def coinWord (c : List Bool) : List Bool := (ofBits c).bits

theorem coinWord_ppt {I : Type} {e : I ↪ List Bool} {c : I → List Bool}
    (hc : ComputableInPolyTime c e encBits) :
    ComputableInPolyTime (fun x => coinWord (c x)) e encBits :=
  natBits.comp (bitsToNat.comp hc)

theorem branch_zmod2 (b : ZMod 2) : branch (word zmod2Code b) = branchBit b := by
  fin_cases b <;> rfl

/-! ## Generic word kernels -/

/-- Public key: `keySize k` bits from the matrix word and the key coins. -/
def keyWord (k : ℕ) (a c : List Bool) : List Bool :=
  emit (keySize k) (fun j => FS.Growing.Regev.pub (k, setupWord k a, coinWord c, j))

/-- Ciphertext head: `uSize k` bits from the matrix word and the encryption coins. -/
def headWord (k : ℕ) (a c : List Bool) : List Bool :=
  emit (uSize k) (fun j => FS.Growing.Regev.head (k, setupWord k a, coinWord c, j))

/-- Ciphertext body of branch `b`: `vSize k` bits from the key, the label and the coins. -/
def bodyWord (k : ℕ) (b : Bool) (K l c : List Bool) : List Bool :=
  emit (vSize k) (fun j => FS.Growing.Regev.body (k, b, K, l, coinWord c, j))

/-- Decryption of branch `b`: `label k` bits from the key coins and the ciphertext word. -/
def decWord (k : ℕ) (b : Bool) (s ct : List Bool) : List Bool :=
  emit (label k) (fun j => FS.Growing.Regev.dec (k, b, coinWord s, ct, j))

section
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ}

theorem keyWord_ppt {a c : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encBits) (hc : ComputableInPolyTime c e encBits) :
    ComputableInPolyTime (fun x => keyWord (k x) (a x) (c x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  exact emit_ppt (keySize_ppt.comp hk) (FS.Growing.Regev.pub_ppt.comp
    ((hk.comp p).prod ((setupWord_ppt (hk.comp p) (ha.comp p)).prod
      ((coinWord_ppt (hc.comp p)).prod j))))

theorem headWord_ppt {a c : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encBits) (hc : ComputableInPolyTime c e encBits) :
    ComputableInPolyTime (fun x => headWord (k x) (a x) (c x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  exact emit_ppt (uSize_ppt.comp hk) (FS.Growing.Regev.head_ppt.comp
    ((hk.comp p).prod ((setupWord_ppt (hk.comp p) (ha.comp p)).prod
      ((coinWord_ppt (hc.comp p)).prod j))))

theorem bodyWord_ppt {b : I → Bool} {K l c : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hb : ComputableInPolyTime b e encBool)
    (hK : ComputableInPolyTime K e encBits) (hl : ComputableInPolyTime l e encBits)
    (hc : ComputableInPolyTime c e encBits) :
    ComputableInPolyTime (fun x => bodyWord (k x) (b x) (K x) (l x) (c x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  exact emit_ppt (vSize_ppt.comp hk) (FS.Growing.Regev.body_ppt.comp
    ((hk.comp p).prod ((hb.comp p).prod ((hK.comp p).prod ((hl.comp p).prod
      ((coinWord_ppt (hc.comp p)).prod j))))))

theorem decWord_ppt {b : I → Bool} {s ct : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hb : ComputableInPolyTime b e encBool)
    (hs : ComputableInPolyTime s e encBits) (hct : ComputableInPolyTime ct e encBits) :
    ComputableInPolyTime (fun x => decWord (k x) (b x) (s x) (ct x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  exact emit_ppt (label_ppt.comp hk) (FS.Growing.Regev.dec_ppt.comp
    ((hk.comp p).prod ((hb.comp p).prod ((coinWord_ppt (hs.comp p)).prod ((hct.comp p).prod j)))))

end

theorem keyWord_exact (k : ℕ) (a : (batch k).RowPub) (r : (batch k).KeyCoins) :
    keyWord k (word (answerCode k .matrix) a) (word (bitsCode (kcSize k)) r) =
      word (batch k).keyCode ((batch k).pubKey a r) := by
  change emit (keySize k) (fun j => FS.Growing.Regev.pub
    (k, setupWord k (word (bitsCode (aSize k)) a), Kernel.coin r, j)) = _
  rw [setupWord_exact]
  exact emit_word _ _

theorem headWord_exact (k : ℕ) (a : (batch k).RowPub) (r : (batch k).EncCoins) :
    headWord k (word (answerCode k .matrix) a) (word (bitsCode (ecSize k)) r) =
      word (bitsCode (uSize k)) (Regev.scheme.head k a r) := by
  change emit (uSize k) (fun j => FS.Growing.Regev.head
    (k, setupWord k (word (bitsCode (aSize k)) a), Kernel.coin r, j)) = _
  rw [setupWord_exact]
  exact emit_word _ _

theorem bodyWord_exact (k : ℕ) (b : ZMod 2) (K : (batch k).Key) (l : (batch k).L)
    (r : (batch k).EncCoins) :
    bodyWord k (branchBit b) (word (batch k).keyCode K) (word (batch k).labCode l)
        (word (bitsCode (ecSize k)) r) =
      word (bitsCode (vSize k)) (Regev.scheme.body k b K l r) :=
  emit_word _ _

theorem decWord_exact (k : ℕ) (s : (batch k).KeyCoins) (ct : (batch k).RowCt) (b : ZMod 2) :
    decWord k (branchBit b) (word (bitsCode (kcSize k)) s) (word (batch k).rowCtCode ct) =
      word (batch k).labCode (Regev.scheme.dec k s ct b) :=
  emit_word _ _

/-! ## Encryption: one head and two bodies -/

/-- The ciphertext word: the head, then the body of branch 0 and the body of branch 1. The key and
label pairs are split at their fixed widths. -/
def encWord (k : ℕ) (a keys labels c : List Bool) : List Bool :=
  headWord k a c ++
    (bodyWord k false (keys.take (keySize k)) (labels.take (label k)) c ++
     bodyWord k true (keys.drop (keySize k)) (labels.drop (label k)) c)

theorem encWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {a keys labels c : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (ha : ComputableInPolyTime a e encBits)
    (hK : ComputableInPolyTime keys e encBits) (hl : ComputableInPolyTime labels e encBits)
    (hc : ComputableInPolyTime c e encBits) :
    ComputableInPolyTime (fun x => encWord (k x) (a x) (keys x) (labels x) (c x)) e encBits := by
  unfold encWord
  apply bitsAppend (headWord_ppt hk ha hc)
  apply bitsAppend
  · exact bodyWord_ppt hk (const false) (bitsTakeWithInput hK (keySize_ppt.comp hk))
      (bitsTakeWithInput hl (label_ppt.comp hk)) hc
  · exact bodyWord_ppt hk (const true) (bitsDropWithInput hK (keySize_ppt.comp hk))
      (bitsDropWithInput hl (label_ppt.comp hk)) hc

theorem encWord_exact (k : ℕ) (a : (batch k).RowPub) (d : (batch k).SharedPub)
    (keys : ZMod 2 → (batch k).Key) (labels : ZMod 2 → (batch k).L)
    (offsets : ZMod 2 → (batch k).Offset) (r : (batch k).EncCoins) :
    encWord k (word (answerCode k .matrix) a) (word ((batch k).keyCode.pi 2) keys)
        (word ((batch k).labCode.pi 2) labels) (word (bitsCode (ecSize k)) r) =
      word (batch k).rowCtCode ((batch k).encrypt a d keys labels offsets r) := by
  have h0 : bodyWord k (branchBit 0) (word (bitsCode (keySize k)) (keys 0))
      (word (bitsCode (label k)) (labels 0)) (word (bitsCode (ecSize k)) r) = _ :=
    bodyWord_exact k 0 (keys 0) (labels 0) r
  have h1 : bodyWord k (branchBit 1) (word (bitsCode (keySize k)) (keys 1))
      (word (bitsCode (label k)) (labels 1)) (word (bitsCode (ecSize k)) r) = _ :=
    bodyWord_exact k 1 (keys 1) (labels 1) r
  change encWord k (word (answerCode k .matrix) a) (word ((bitsCode (keySize k)).pi 2) keys)
    (word ((bitsCode (label k)).pi 2) labels) (word (bitsCode (ecSize k)) r) = _
  rw [encWord, takeTwo, dropTwo, takeTwo, dropTwo, headWord_exact]
  change _ ++ (bodyWord k (branchBit 0) _ _ _ ++ bodyWord k (branchBit 1) _ _ _) = _
  rw [h0, h1]
  change _ = word (ctCode k) (_, _, _)
  simp only [ctCode, word_prod]

/-! ## `formatValid` -/

/-- Every ciphertext of `batch k` is well formed. -/
theorem formatValid_true (k : ℕ) (ct : (batch k).RowCt) : (batch k).formatValid ct = true := rfl

/-! ## Programs in the style of `Efficiency/Honest/Primitives.lean` -/

/-- `(k, (matrix, key coins))`. -/
def pubKey : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits where
  run x := keyWord x.1 x.2.1 x.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encTwo)
    exact keyWord_ppt x.fst' x.snd'.fst' x.snd'.snd'

theorem pubKey_exact (k : ℕ) (a : (batch k).RowPub) (r : (batch k).KeyCoins) :
    pubKey.run (k, word (answerCode k .matrix) a, word (bitsCode (kcSize k)) r) =
      word (batch k).keyCode ((batch k).pubKey a r) :=
  keyWord_exact k a r

/-- `(k, (matrix, encryption coins))`. -/
def head : Program (ℕ × Two) (List Bool) (encProd encUnary encTwo) encBits where
  run x := headWord x.1 x.2.1 x.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encTwo)
    exact headWord_ppt x.fst' x.snd'.fst' x.snd'.snd'

theorem head_exact (k : ℕ) (a : (batch k).RowPub) (r : (batch k).EncCoins) :
    head.run (k, word (answerCode k .matrix) a, word (bitsCode (ecSize k)) r) =
      word (bitsCode (uSize k)) (Regev.scheme.head k a r) :=
  headWord_exact k a r

/-- The head of `(batch k).encrypt` is `Regev.scheme.head`. -/
theorem head_encrypt (k : ℕ) (a : (batch k).RowPub) (d : (batch k).SharedPub)
    (keys : ZMod 2 → (batch k).Key) (labels : ZMod 2 → (batch k).L)
    (offsets : ZMod 2 → (batch k).Offset) (r : (batch k).EncCoins) :
    ((batch k).encrypt a d keys labels offsets r).1 = Regev.scheme.head k a r :=
  rfl

/-- `(k, (branch bit, key, label, encryption coins))`. -/
def body : Program (ℕ × Four) (List Bool) (encProd encUnary encFour) encBits where
  run x := bodyWord x.1 (branch x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encFour)
    exact bodyWord_ppt x.fst' (branch_lift x.snd'.fst') x.snd'.snd'.fst' x.snd'.snd'.snd'.fst'
      x.snd'.snd'.snd'.snd'

theorem body_exact (k : ℕ) (b : ZMod 2) (K : (batch k).Key) (l : (batch k).L)
    (r : (batch k).EncCoins) :
    body.run (k, word zmod2Code b, word (batch k).keyCode K, word (batch k).labCode l,
        word (bitsCode (ecSize k)) r) =
      word (bitsCode (vSize k)) (Regev.scheme.body k b K l r) := by
  change bodyWord k (branch (word zmod2Code b)) _ _ _ = _
  rw [branch_zmod2]
  exact bodyWord_exact k b K l r

/-- The two bodies of `(batch k).encrypt` are `body` at branches 0 and 1. -/
theorem body_encrypt (k : ℕ) (a : (batch k).RowPub) (d : (batch k).SharedPub)
    (keys : ZMod 2 → (batch k).Key) (labels : ZMod 2 → (batch k).L)
    (offsets : ZMod 2 → (batch k).Offset) (r : (batch k).EncCoins) :
    ((batch k).encrypt a d keys labels offsets r).2 =
      (Regev.scheme.body k 0 (keys 0) (labels 0) r, Regev.scheme.body k 1 (keys 1) (labels 1) r) :=
  rfl

/-- `(k, (matrix, shared, keys, labels, offsets, encryption coins))`. -/
def encrypt : Program (ℕ × Six) (List Bool) (encProd encUnary encSix) encBits where
  run x := encWord x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2
  ppt := by
    have x := id' (encIn := encProd encUnary encSix)
    exact encWord_ppt x.fst' x.snd'.fst' x.snd'.snd'.snd'.fst' x.snd'.snd'.snd'.snd'.fst'
      x.snd'.snd'.snd'.snd'.snd'.snd'

theorem encrypt_exact (k : ℕ) (a : (batch k).RowPub) (d : (batch k).SharedPub)
    (keys : ZMod 2 → (batch k).Key) (labels : ZMod 2 → (batch k).L)
    (offsets : ZMod 2 → (batch k).Offset) (r : (batch k).EncCoins) :
    encrypt.run (k, word (answerCode k .matrix) a, word (answerCode k .shared) d,
        word ((batch k).keyCode.pi 2) keys, word ((batch k).labCode.pi 2) labels,
        word ((batch k).offsetCode.pi 2) offsets, word (bitsCode (ecSize k)) r) =
      word (batch k).rowCtCode ((batch k).encrypt a d keys labels offsets r) :=
  encWord_exact k a d keys labels offsets r

/-- `(k, (shared, key coins, ciphertext, branch bit, offset))`. -/
def dec : Program (ℕ × Five) (List Bool) (encProd encUnary encFive) encBits where
  run x := decWord x.1 (branch x.2.2.2.2.1) x.2.2.1 x.2.2.2.1
  ppt := by
    have x := id' (encIn := encProd encUnary encFive)
    exact decWord_ppt x.fst' (branch_lift x.snd'.snd'.snd'.snd'.fst') x.snd'.snd'.fst'
      x.snd'.snd'.snd'.fst'

theorem dec_exact (k : ℕ) (d : (batch k).SharedPub) (s : (batch k).KeyCoins)
    (ct : (batch k).RowCt) (b : ZMod 2) (o : (batch k).Offset) :
    dec.run (k, word (answerCode k .shared) d, word (bitsCode (kcSize k)) s,
        word (batch k).rowCtCode ct, word zmod2Code b, word (batch k).offsetCode o) =
      word (batch k).labCode ((batch k).dec d ((batch k).secret s) ct b o) := by
  change decWord k (branch (word zmod2Code b)) _ _ = _
  rw [branch_zmod2]
  exact decWord_exact k s ct b

/-- `(k, ciphertext)`: constantly `true`. -/
def format : Program (ℕ × List Bool) Bool encSized encBool where
  run _ := true
  ppt := const true

theorem format_exact (k : ℕ) (ct : (batch k).RowCt) :
    format.run (k, word (batch k).rowCtCode ct) = (batch k).formatValid ct := rfl

/-! ## Bridges to the X2a programs -/

theorem pubKey_run (x : ℕ × Two) : pubKey.run x = Sample.pubRun x := rfl

theorem encrypt_run (x : ℕ × Six) :
    encrypt.run x = Sample.encRun (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2) := rfl

theorem dec_run (x : ℕ × Five) :
    dec.run x = Sample.decRun (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.RegevWord