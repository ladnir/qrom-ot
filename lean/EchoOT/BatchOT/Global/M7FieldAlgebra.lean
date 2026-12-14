import EchoOT.BatchOT.Global.M7Field
import EchoOT.BatchOT.Global.M6HonestQPTTagRows
import EchoOT.BatchOT.Global.M6HonestQPTSenderPacketRows
import EchoOT.Compressed.AsymBinary38Words

/-! Binary algebra and address index programs for the growing family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Field

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing38 FS.Asym.Narrow.Binary38 EchoOT.BatchOTq M6PartyUniform
open M6NetworkPorts (word)
open M6HonestQPTField M6HonestQPTAddrWord

variable (R : Row)

theorem localWidths : M6HonestQPTFirst.LocalWidths (params R) := by
  let c := fun (k : ℕ) (i : Fin 8) => inCode (params R k) (addrDomEquiv.symm i)
  have wr : HasWidth (fun k => rowCode (params R k)) := indexWidth (fieldWidths R).rows
  have wj : HasWidth (fun k => outIxCode (params R k)) := indexWidth n_ppt
  have wc : HasWidth (fun k => (params R k).checkCode) := indexWidth checks_ppt
  have wb : HasWidth (fun _ => zmod2Code) := const 1
  let w := fieldWidths R
  have hc : ∀ i, HasWidth (fun k => c k i) := by
    intro i
    fin_cases i
    · exact wr
    · exact const 0
    · exact width_prod wr (width_prod wb (width_prod w.key w.pad))
    · exact width_prod wr (width_prod wb w.pad)
    · exact w.seed
    · exact w.seed
    · exact width_prod w.salt (width_prod w.seed (width_prod wc (width_prod wb w.label)))
    · exact width_prod w.outSalt (width_prod wj (width_prod wb w.label))
  exact unary_add' (const (BitCode.tagWidth 8)) (maxWidth_ppt hc)

def checkIndex : M6HonestQPTTags.CheckIndex (params R) (D R) where
  run k j := index (Nat.clog 2 (checks k)) j
  ppt := index_lift (indexWidth (checks_ppt.comp (ComputableInPolyTime.fst _ _)))
    (ComputableInPolyTime.snd _ _)
  exact k j := by
    rw [index_exact]
    rfl

theorem word_cons {m : ℕ} (b : ZMod 2) (w : Bits m) :
    word (bitsCode (m + 1)) (Fin.cons b w) = word zmod2Code b ++ word (bitsCode m) w := by
  change List.ofFn ((bitsCode (m + 1)).enc (Fin.cons b w)) =
    word zmod2Code b ++ List.ofFn ((bitsCode m).enc w)
  rw [code_bits, code_bits, List.ofFn_succ]
  congr 1
  · fin_cases b <;> rfl
def odd : M6HonestQPTSender.OddWord (params R) (T R) where
  run x := true :: x.2
  ppt := bitsCons (const true) (ComputableInPolyTime.snd _ _)
  exact k x := by
    have h : Fin.cons 1 (Fin.tail x.val) = x.val :=
      congrArg Subtype.val ((oddEquiv R k).left_inv x)
    change true :: word (bitsCode (tail k)) (Fin.tail x.val) =
      word (bitsCode (tail k + 1)) x.val
    calc
      _ = word zmod2Code 1 ++ word (bitsCode (tail k)) (Fin.tail x.val) := rfl
      _ = word (bitsCode (tail k + 1)) (Fin.cons 1 (Fin.tail x.val)) := (word_cons _ _).symm
      _ = _ := congrArg (word (bitsCode (tail k + 1))) h

def xorWord (x : BinaryInput) : List Bool := x.2.1.zipWith Bool.xor x.2.2

theorem xorWord_ppt : ComputableInPolyTime xorWord encBinary encBits :=
  bitsZipWithInput Bool.xor
    ((ComputableInPolyTime.snd encUnary (encProd encBits encBits)).fst')
    ((ComputableInPolyTime.snd encUnary (encProd encBits encBits)).snd')

def addProgram (m : ℕ → ℕ) : Binary (fun k => bitsCode (m k)) (fun k => bitsCode (m k))
    (fun k => bitsCode (m k)) (fun _ x y => x + y) :=
  ⟨xorWord, xorWord_ppt, fun _ x y => code_add x y⟩

def subProgram (m : ℕ → ℕ) : Binary (fun k => bitsCode (m k)) (fun k => bitsCode (m k))
    (fun k => bitsCode (m k)) (fun _ x y => x - y) :=
  ⟨xorWord, xorWord_ppt, fun _ x y => code_sub x y⟩

def algebra : Algebra (params R) (D R) where
  labAdd := addProgram label
  keyAdd := addProgram keySize
  keySub := subProgram keySize
  padAdd := addProgram n
  msgAdd := addProgram n
  parity := {
    run := fun x => x.2.take 1
    ppt := bitsTakeWithInput (ComputableInPolyTime.snd _ _) (const 1)
    exact := by
      intro k x
      change Bits (tail k + 1) at x
      change (word (bitsCode (tail k + 1)) x).take 1 = word zmod2Code (x 0)
      have hx := (congrArg (word (bitsCode (tail k + 1))) (Fin.cons_self_tail x)).symm
      rw [hx, word_cons]
      have hl : (word zmod2Code (x 0)).length = 1 := length_word _ _
      exact List.take_left' hl }
  zero := fun k => List.replicate (label k) false
  zero_ppt := (bitsReplicate false).comp label_ppt
  zero_exact k := (code_zero (label k)).symm

end EchoOT.BatchOT.Global.M7Field
