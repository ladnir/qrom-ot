import EchoOT.BatchOT.Global.M7SampleDefaultWord
import EchoOT.BatchOT.Global.M7RateCarrier
import EchoOT.BatchOT.Global.M7GatesExtend
import EchoOT.BatchOT.Global.M6DeckChallenge
import EchoOT.BatchOT.Global.M6SimQPTValidity

/-! The shared native key port and a strict conversion from decision-LWE challenges. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
namespace EchoOT.BatchOT.Global.M7SampleMatrix

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq FS.Growing38
open M6NetworkPorts M6FixedCodec M6PartyUniform M6HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime

abbrev F := M7Rate.F
abbrev matrix (k : ℕ) : BitCode (F k).RowPub := bitsCode (aSize k)

theorem matrixWidth : HasWidth matrix := bits_width_ppt aSize_ppt

def matrixDefault : DefaultWord matrix := M7SampleDefaults.bits aSize_ppt

theorem matrixCode : UniformCode matrix :=
  ⟨matrixWidth, M7Field.valid_full matrixWidth fun _ => M7Field.bits_full _⟩

private abbrev code (k : ℕ) := challenge (F k) (matrix k)
private abbrev widths := M7Field.fieldWidths Regev.scheme

private def challengeDefault : DefaultWord code :=
  (matrixDefault.prod (M7SampleDefaults.key Regev.scheme)).row widths.rows

private def queryEquiv : Sender.KeyQ ≃ Unit where
  toFun _ := ()
  invFun _ := .challenge
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

def port : M6Sender.KeyReplyPort F :=
  DepWordInterface.net (fun k => M6NetworkPorts.port (BitCode.unit.transfer queryEquiv)
    (code k) .challenge (challengeDefault.val k))

theorem normalization : port.UniformNormalization := by
  have forget : ComputableInPolyTime (fun x : ℕ × (Unit × List Bool) => (x.1,x.2.2))
      (DepWordInterface.normInput Unit) encSizedWord :=
    (fst _ _).prod ((snd _ _).comp (snd _ _))
  refine ⟨const [], ?_⟩
  have h := normalize_ppt code challengeDefault.val
    (M6SimQPT.valid_rows (valid_prod matrixCode.valid (M7Field.fieldValidity Regev.scheme).key matrixWidth)
      (width_prod matrixWidth widths.key) widths.rows) challengeDefault.ppt
  exact h.comp forget

def challengeCode : M6Rows.ChallengeCode matrix port where
  width := matrixWidth
  norm := normalization
  layout _ _ := rfl
  field := M7Gates.extendCode matrix answers matrixWidth answers_ppt
    (fun k => (bits_width _).trans_le (by unfold answers; omega))

end EchoOT.BatchOT.Global.M7SampleMatrix
