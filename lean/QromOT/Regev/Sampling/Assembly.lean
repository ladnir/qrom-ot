import QromOT.Regev.Sampling.Defaults
import QromOT.Regev.Sampling.Matrix
import QromOT.Regev.Encoding.Algebra
import QromOT.Regev.Encoding.Crypto
import QromOT.Regev.Encoding.Tail

/-! Concrete sampler and protocol fields for the native decision-LWE reductions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace QromOT.BatchOT.Global.RegevSampleAssembly

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum QromOT.BatchOT QromOT.BatchOTq FS.Growing
open CertifiedProfile CertifiedFixedCodec RegevSample
open scoped NNReal

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)
  {s : ℕ} (sidCode : Sid ↪ BitString s) (coords : ∀ k, CertifiedHash.Codecs (F k))

def reductionFields (dims : CertifiedFixed.Widths F sidCode coords)
    (publicWords : CertifiedFixed.PublicWords sidCode coords sid)
    (writes : CertifiedRows.WriteFields F D)
    (read : HonestQPTReadWord.ReadFields F sid) :
    ReductionFields I D sid RegevSampleMatrix.port sidCode coords where
  tapes := T
  mat := RegevSampleMatrix.matrix
  tail := tail
  dims := dims
  publicWords := publicWords
  writes := writes
  sizes := RegevField.fieldWidths Regev.scheme
  images := RegevField.fieldValidity Regev.scheme
  matrixCode := RegevSampleMatrix.matrixCode
  tailCode := ⟨tailWidth, RegevField.valid_full tailWidth tailFull⟩
  challenge := RegevSampleMatrix.challengeCode
  read := read
  alg := RegevField.algebra Regev.scheme
  crypt := RegevField.crypto
  odd := RegevField.odd Regev.scheme
  index := RegevField.checkIndex Regev.scheme
  localWidths := RegevField.localWidths Regev.scheme
  messageFull := RegevField.messageFull Regev.scheme
  cold := RegevSampleDefaults.coldDefault
  key := RegevSampleDefaults.key Regev.scheme
  pad := RegevSampleDefaults.pad Regev.scheme
  keygen := RegevSampleDefaults.keygen Regev.scheme
  seed := RegevSampleDefaults.seed Regev.scheme
  outSeed := RegevSampleDefaults.outSeed Regev.scheme
  sender := sender
  passive := passive
  err := fun _ => 0
  small := negligible_zero
  senderError := senderError
  passiveError := passiveError

def mask : PassiveQPT.MaskTails I.hide tail :=
  RegevField.maskTails Regev.scheme (statistical Regev.scheme)

theorem matrixLaw (k : ℕ) :
    (CertifiedSender.realRow (I.key k)).map (RegevSampleMatrix.format.codec k) =
      LWE.publicMatrixLaw (n k) (samples k) (Regev.sampledNoise k) :=
  RegevSampleMatrix.law k (I.key k) (ProbComp.eval_uniform (FS.Growing.Bits (kcSize k)))

end QromOT.BatchOT.Global.RegevSampleAssembly
