import QromOT.Regev.Encoding.Kernel
import QromOT.Grouped.LatticeParams

/-! # X2a: the Regev row algorithms of the grouped parameters as word programs

The grouped parameters `batch k` reuse the growing Regev row cipher `scheme` unchanged
(`(batch k).pubKey = scheme.pub k`, `encrypt` is one head and two bodies, `dec = scheme.dec k`).
Its uniform word kernels `RegevField.keyProgram`, `encWord`, `decProgram` are reused. They are
indexed by the security parameter only: the row kernels read the matrix in the binary setup
layout `Kernel.setup k a`, the matrix code zero-extended to the binary answer width `answers k`
(`setupWord_eq`); no binary row count enters otherwise. The four-way programs take the plain field
words (the matrix answer prefix `word (bitsCode (aSize k)) a`, as returned by `answerPart`):

| program | input `(k, ...)` | exact output |
|---|---|---|
| `pubRun` | matrix, key coins | `word (bitsCode (keySize k)) ((batch k).pubKey a r)` |
| `encRun` | matrix, two keys, two labels, encryption coins | `word (ctCode k) ((batch k).encrypt a d K l o e)` |
| `decRun` | key coins, ciphertext, branch bit | `word (bitsCode (label k)) ((batch k).dec d s c b o)` |

Each is `ComputableInPolyTime` with the unary parameter and framed word fields (`*_ppt`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Sample

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing FS.Asym.Narrow.BinaryWords QromOT.BatchOTq
open QromOT.BatchOT.Global QromOT.BatchOT.Global.RegevField
open CertifiedNetworkPorts (word)
open HonestQPTField
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)

/-- The matrix word zero-extended to the binary setup width. -/
def setupWord (k : ℕ) (a : List Bool) : List Bool :=
  a ++ List.replicate (answers k - aSize k) false

theorem setupWord_ppt {α : Type} {input : α ↪ List Bool} {κ : α → ℕ} {a : α → List Bool}
    (hκ : ComputableInPolyTime κ input encUnary) (ha : ComputableInPolyTime a input encBits) :
    ComputableInPolyTime (fun x => setupWord (κ x) (a x)) input encBits :=
  bitsAppend ha ((bitsReplicate false).comp
    (unary_sub' (answers_ppt.comp hκ) (aSize_ppt.comp hκ)))

/-- The row kernels' setup word of a matrix is its zero-extended code word. -/
theorem setupWord_eq (k : ℕ) (a : Bits (aSize k)) :
    setupWord k (word (bitsCode (aSize k)) a) = Kernel.setup k a := by
  have hw : (bitsCode (aSize k)).width ≤ answers k := by
    rw [code_width]
    unfold answers
    omega
  rw [Kernel.setup, extend, Equiv.apply_symm_apply]
  change _ = List.ofFn (BitCode.padBits (answers k) ((bitsCode (aSize k)).enc a))
  rw [padWord hw]
  exact congrArg (fun m => List.ofFn ((bitsCode (aSize k)).enc a) ++ List.replicate (answers k - m)
    false) (code_width _).symm

/-! ## Public keys -/

/-- The public key from the matrix word and the key-coin word. -/
def pubRun (x : ℕ × List Bool × List Bool) : List Bool :=
  keyProgram.run (x.1, setupWord x.1 x.2.1, x.2.2)

theorem pubRun_ppt : ComputableInPolyTime pubRun (encProd encUnary encTwo) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encTwo
  have hx := ComputableInPolyTime.snd encUnary encTwo
  exact keyProgram.ppt.comp (hk.prod ((setupWord_ppt hk hx.fst').prod hx.snd'))

theorem pubRun_word (k : ℕ) (a : (batch k).RowPub) (r : (batch k).KeyCoins) :
    pubRun (k, word (bitsCode (aSize k)) a, word (bitsCode (kcSize k)) r) =
      word (bitsCode (keySize k)) ((batch k).pubKey a r) := by
  unfold pubRun
  rw [setupWord_eq]
  change emit (keySize k) (fun j => Regev.pub (k, Kernel.setup k a, Kernel.coin r, j)) = _
  exact emit_word _ _

/-! ## Encryption -/

/-- One row ciphertext (head and two bodies) from the matrix word, the two key words, the two
label words and the encryption-coin word. -/
def encRun (x : ℕ × List Bool × List Bool × List Bool × List Bool) : List Bool :=
  encWord (x.1, setupWord x.1 x.2.1, [], x.2.2.1, x.2.2.2.1, [], x.2.2.2.2)

theorem encRun_ppt : ComputableInPolyTime encRun (encProd encUnary encFour) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encFour
  have hx := ComputableInPolyTime.snd encUnary encFour
  exact encWord_ppt.comp (hk.prod ((setupWord_ppt hk hx.fst').prod ((const []).prod
    (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod ((const []).prod hx.snd'.snd'.snd'))))))

theorem encRun_word (k : ℕ) (a : (batch k).RowPub) (d : (batch k).SharedPub)
    (keys : ZMod 2 → (batch k).Key) (labels : ZMod 2 → (batch k).L)
    (offsets : ZMod 2 → (batch k).Offset) (coins : (batch k).EncCoins) :
    encRun (k, word (bitsCode (aSize k)) a, word ((bitsCode (keySize k)).pi 2) keys,
      word ((bitsCode (label k)).pi 2) labels, word (bitsCode (ecSize k)) coins) =
      word (ctCode k) ((batch k).encrypt a d keys labels offsets coins) := by
  unfold encRun
  rw [setupWord_eq]
  simp only [encWord, takeTwo, dropTwo, ctCode, CertifiedPartyUniform.word_prod]
  rw [emit_word, emit_word, emit_word]
  rfl

/-! ## Decryption -/

/-- One decrypted label from the key-coin word, the ciphertext word and the branch-bit word. -/
def decRun (x : ℕ × List Bool × List Bool × List Bool) : List Bool :=
  decProgram.run (x.1, [], x.2.1, x.2.2.1, x.2.2.2, [])

theorem decRun_ppt : ComputableInPolyTime decRun (encProd encUnary encThree) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encThree
  have hx := ComputableInPolyTime.snd encUnary encThree
  exact decProgram.ppt.comp (hk.prod ((const []).prod (hx.fst'.prod (hx.snd'.fst'.prod
    (hx.snd'.snd'.prod (const []))))))

theorem decRun_word (k : ℕ) (d : (batch k).SharedPub) (s : (batch k).Secret) (c : (batch k).RowCt)
    (b : ZMod 2) (o : (batch k).Offset) :
    decRun (k, word (bitsCode (kcSize k)) s, word (ctCode k) c, word zmod2Code b) =
      word (bitsCode (label k)) ((batch k).dec d s c b o) := by
  have hb : branch (word zmod2Code b) = branchBit b := by fin_cases b <;> rfl
  change emit (label k) (fun j => Regev.dec
    (k, branch (word zmod2Code b), Kernel.coin s, word (ctCode k) c, j)) = _
  rw [hb, emit_word]
  rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.Sample
