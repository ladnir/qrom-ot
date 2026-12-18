import QromOT.Grouped.Certified.Codes.Address

/-! # W2a: word codes for the oracle answers

Each purpose `d` has an answer code `answerCode k d : BitCode ((shape k).Answer d)`; all of them
are *full* (every word of the right width is a code). The global answer register has the fixed
width `answerSize k`, which bounds every answer code (`answer_fit`, from the size lemmas in
`Certified/Sizes.lean`). The answer of `x` is its code followed by zeros (`answerEmb`,
`answer_word`).

Left inverse: `readAnswer k x` reads the first `(answerCode k x.1).width` bits back
(`readAnswer_answerEmb`); in particular `Function.invFun (answerEmb k x)` is that left inverse on
the range (`invFun_answerEmb`). As a word program, `answerPart d` (the prefix of the answer word)
is polynomial time (`answerPart_ppt`, `answerPart_word`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing FS.Asym
open Global Global.CertifiedPartyUniform Global.CertifiedNetworkPorts
open Global.RegevField (valid_full bits_full pi_full bit_full)

/-- A bit vector as its bits. -/
def bvCode (m : ℕ) : BitCode (BitVec m) := (BitCode.bits m).transfer (bitVecEquiv m)

/-- **The answer code** of the purpose `d`. -/
def answerCode (k : ℕ) : (d : Purpose) → BitCode ((shape k).Answer d)
  | .matrix => bitsCode (aSize k)
  | .shared => bitsCode 0
  | .inner => bitsCode (n k * 2)
  | .outer => bitsCode (keySize k)
  | .pad => (bitsCode (label k)).pi 2
  | .check => gridCode (count k) (Check.size (rawRows k) (count k))
  | .tweak => bitsCode (FS.Growing.tail k)
  | .tag => bitCode
  | .output => bitsCode (n k)
  | .first => bvCode (digestSize k)
  | .bind => bvCode (digestSize k)
  | .challenge => bitsCode (digestSize k)

/-! ### Every answer fits in `answerSize k` -/

theorem answer_fit (k : ℕ) (d : Purpose) : (answerCode k d).width ≤ answerSize k := by
  have hb (m : ℕ) : (bitsCode m).width = m := bits_width m
  cases d <;> simp only [answerCode, hb, BitCode.pi_width, gridCode, bitCode, bvCode,
    BitCode.transfer_width, BitCode.bits_width, BitCode.zmod_width]
  · exact le_answerSize_aSize k
  · exact Nat.zero_le _
  · exact le_answerSize_pad k
  · exact le_answerSize_keySize k
  · exact labelPair_le_answerSize k
  · exact le_answerSize_check k
  · exact le_answerSize_tail k
  · exact one_le_answerSize k
  · exact le_answerSize_n k
  · exact digestSize_le_answerSize k
  · exact digestSize_le_answerSize k
  · exact digestSize_le_answerSize k

/-! ### The answer embedding and its left inverse -/

/-- **The answer of `x`**: its code, then zeros up to `answerSize k`. -/
def answerEmb (k : ℕ) (x : (shape k).Address) :
    (shape k).Value x ↪ (Fin (answerSize k) → Bool) :=
  ⟨fun v => BitCode.padBits (answerSize k) ((answerCode k x.1).enc v),
    (BitCode.padBits_injective (answer_fit k x.1)).comp (answerCode k x.1).enc.injective⟩

/-- Read an answer back from the answer register. -/
def readAnswer (k : ℕ) (x : (shape k).Address) (y : Fin (answerSize k) → Bool) :
    Option ((shape k).Value x) :=
  (answerCode k x.1).dec (BitCode.unpadBits _ (answer_fit k x.1) y)

theorem readAnswer_answerEmb (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    readAnswer k x (answerEmb k x v) = some v := by
  simp only [readAnswer, answerEmb, Function.Embedding.coeFn_mk, BitCode.unpadBits_padBits,
    BitCode.dec_enc]

/-- The read of `E.read` (`Function.invFun (E.answer x)`) inverts the answer on its range. -/
theorem invFun_answerEmb (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    Function.invFun (answerEmb k x) (answerEmb k x v) = v :=
  Function.leftInverse_invFun (answerEmb k x).injective v

theorem invFun_eq_readAnswer (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    some (Function.invFun (answerEmb k x) (answerEmb k x v)) = readAnswer k x (answerEmb k x v) := by
  rw [invFun_answerEmb, readAnswer_answerEmb]

/-- **The answer word.** -/
theorem answer_word (k : ℕ) (d : Purpose) (x : (shape k).Input d) (v : (shape k).Answer d) :
    List.ofFn (answerEmb k ⟨d, x⟩ v) =
      word (answerCode k d) v ++ List.replicate (answerSize k - (answerCode k d).width) false :=
  ofFn_padBits (answer_fit k d) _

/-- The code word of the answer inside an answer word. -/
def answerPart (d : Purpose) (p : SizedWord) : List Bool := p.2.take (answerCode p.1 d).width

theorem answerPart_word (k : ℕ) (d : Purpose) (x : (shape k).Input d) (v : (shape k).Answer d) :
    answerPart d (k, List.ofFn (answerEmb k ⟨d, x⟩ v)) = word (answerCode k d) v := by
  rw [answerPart, answer_word, ← length_word (answerCode k d) v]
  simp

/-! ### Widths and validity -/

theorem answerWidth (d : Purpose) : HasWidth (fun k => answerCode k d) := by
  cases d
  · exact bitsW aSize_ppt
  · exact bitsW (const 0)
  · exact bitsW padSize_ppt
  · exact bitsW keySize_ppt
  · exact width_pi (bitsW label_ppt) (const 2)
  · exact width_pi (bitsW checkSize_ppt) count_ppt
  · exact bitsW tail_ppt
  · exact bitWidth
  · exact bitsW n_ppt
  · exact digestSize_ppt
  · exact digestSize_ppt
  · exact bitsW digestSize_ppt

theorem bvCode_full (m : ℕ) : Function.Surjective (bvCode m).enc := fun w =>
  ⟨(bitVecEquiv m).symm w, (bitVecEquiv m).apply_symm_apply w⟩

/-- Every answer code is full. -/
theorem answer_full (k : ℕ) (d : Purpose) : Function.Surjective (answerCode k d).enc := by
  cases d
  · exact bits_full _
  · exact bits_full _
  · exact bits_full _
  · exact bits_full _
  · exact pi_full _ (bits_full _) _
  · exact pi_full _ (bits_full _) _
  · exact bits_full _
  · exact bit_full
  · exact bits_full _
  · exact bvCode_full _
  · exact bvCode_full _
  · exact bits_full _

theorem answerValidity (d : Purpose) : HasValidation (fun k => answerCode k d) :=
  valid_full (answerWidth d) fun k => answer_full k d

theorem answerPart_ppt (d : Purpose) :
    ComputableInPolyTime (answerPart d) encSizedWord encBits := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  exact bitsTakeWithInput hw ((answerWidth d).comp hk)

end QromOT.BatchOT.Grouped.Lattice.FourWay
