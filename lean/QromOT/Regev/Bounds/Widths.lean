import QromOT.Regev.Encoding.Inputs
import QromOT.Regev.Oracle.Extend

/-! # Uniform widths and main-table writes for the shared hash layout -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevRateWidths

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq FS.Growing CertifiedPartyUniform

variable (R : Row)

theorem addr : ComputableInPolyTime (fun k => bits (params R k).Addr) encUnary encUnary :=
  RegevField.localWidths R

theorem port (h : HashPort) :
    ComputableInPolyTime (fun k => h.inputBits (params R k)) encUnary encUnary := by
  cases h
  · exact addr R
  · exact RegevField.packetWidth R
  · exact RegevField.flight1Width R
  · exact RegevField.digestsWidth

theorem sup : ComputableInPolyTime
    (fun k => BitCode.supWidth GlobalLayout.portIndex
      (fun h => BitCode.bits (h.inputBits (params R k)))) encUnary encUnary :=
  maxWidth_ppt (A := fun k i => BitCode.bits
    ((GlobalLayout.portIndex.symm i).inputBits (params R k)))
    (fun i => port R (GlobalLayout.portIndex.symm i))

theorem address (Sid : Type) [Session Sid] :
    ComputableInPolyTime (fun k => GlobalLayout.addressBits (params R k) Sid) encUnary encUnary :=
  unary_add' (const (Session.wire (Sid := Sid)).width)
    (unary_add' (const (BitCode.tagWidth 4)) (sup R))

theorem answer : ComputableInPolyTime
    (fun k => GlobalLayout.answerBits (params R k)) encUnary encUnary :=
  unary_max.comp (answers_ppt.prod (unary_max.comp
    (digest_ppt.prod (bits_width_ppt digest_ppt))))

theorem extra : ComputableInPolyTime
    (fun k => CertifiedRows.padding (params R k)) encUnary encUnary :=
  unary_sub' (sup R) (addr R)

theorem width : ComputableInPolyTime
    (fun k => GlobalLayout.answerBits (params R k) - (params R k).w) encUnary encUnary :=
  unary_sub' (answer R) answers_ppt

def writeFields : CertifiedRows.WriteFields (params R) (RegevField.D R) where
  alg := RegevField.algebra R
  rows := rows_ppt.of_enc_eq fun k => congrArg encUnary (Fintype.card_fin (rows k))
  addr := addr R
  extra := extra R
  width := width R
  h := RegevGates.extendCode (fun k => bitsCode (n k)) answers (bits_width_ppt n_ppt)
    answers_ppt fun k => by rw [FS.Growing.bits_width]; unfold answers; omega
  f := RegevGates.extendCode (fun k => bitsCode (keySize k)) answers (bits_width_ppt keySize_ppt)
    answers_ppt fun k => by rw [FS.Growing.bits_width]; unfold answers; omega

end QromOT.BatchOT.Global.RegevRateWidths
