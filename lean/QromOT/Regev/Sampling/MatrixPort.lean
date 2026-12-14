import QromOT.Regev.Sampling.DefaultWord
import QromOT.Regev.Bounds.Carrier
import QromOT.Regev.Oracle.Extend
import QromOT.Efficiency.Sampling.Challenge
import QromOT.Efficiency.Simulator.Validity

/-! The shared native key port and a strict conversion from decision-LWE challenges. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
namespace QromOT.BatchOT.Global.RegevSampleMatrix

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq FS.Growing
open CertifiedNetworkPorts CertifiedFixedCodec CertifiedPartyUniform HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime

abbrev F := RegevRate.F
abbrev matrix (k : ℕ) : BitCode (F k).RowPub := bitsCode (aSize k)

theorem matrixWidth : HasWidth matrix := bits_width_ppt aSize_ppt

def matrixDefault : DefaultWord matrix := RegevSampleDefaults.bits aSize_ppt

theorem matrixCode : UniformCode matrix :=
  ⟨matrixWidth, RegevField.valid_full matrixWidth fun _ => RegevField.bits_full _⟩

private abbrev code (k : ℕ) := challenge (F k) (matrix k)
private abbrev widths := RegevField.fieldWidths Regev.scheme

private def challengeDefault : DefaultWord code :=
  (matrixDefault.prod (RegevSampleDefaults.key Regev.scheme)).row widths.rows

private def queryEquiv : Sender.KeyQ ≃ Unit where
  toFun _ := ()
  invFun _ := .challenge
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

def port : CertifiedSender.KeyReplyPort F :=
  DepWordInterface.net (fun k => CertifiedNetworkPorts.port (BitCode.unit.transfer queryEquiv)
    (code k) .challenge (challengeDefault.val k))

theorem normalization : port.UniformNormalization := by
  have forget : ComputableInPolyTime (fun x : ℕ × (Unit × List Bool) => (x.1,x.2.2))
      (DepWordInterface.normInput Unit) encSizedWord :=
    (fst _ _).prod ((snd _ _).comp (snd _ _))
  refine ⟨const [], ?_⟩
  have h := normalize_ppt code challengeDefault.val
    (SimQPT.valid_rows (valid_prod matrixCode.valid (RegevField.fieldValidity Regev.scheme).key matrixWidth)
      (width_prod matrixWidth widths.key) widths.rows) challengeDefault.ppt
  exact h.comp forget

def challengeCode : CertifiedRows.ChallengeCode matrix port where
  width := matrixWidth
  norm := normalization
  layout _ _ := rfl
  field := RegevGates.extendCode matrix answers matrixWidth answers_ppt
    (fun k => (bits_width _).trans_le (by unfold answers; omega))

end QromOT.BatchOT.Global.RegevSampleMatrix
