import EchoOT.BatchOT.Global.M7SampleDefaults
import EchoOT.BatchOT.Global.M7SampleMatrix
import EchoOT.BatchOT.Global.M7FieldAlgebra
import EchoOT.BatchOT.Global.M7FieldCrypto
import EchoOT.BatchOT.Global.M7FieldTail

/-! Concrete sampler and protocol fields for the native decision-LWE reductions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EchoOT.BatchOT.Global.M7SampleAssembly

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum EchoOT.BatchOT EchoOT.BatchOTq FS.Growing38
open M6Profile M6FixedCodec M7Sample
open scoped NNReal

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)
  {s : ℕ} (sidCode : Sid ↪ BitString s) (coords : ∀ k, M6Hash.Codecs (F k))

def reductionFields (dims : M6Fixed.Widths F sidCode coords)
    (publicWords : M6Fixed.PublicWords sidCode coords sid)
    (writes : M6Rows.WriteFields F D)
    (read : M6HonestQPTReadWord.ReadFields F sid) :
    ReductionFields I D sid M7SampleMatrix.port sidCode coords where
  tapes := T
  mat := M7SampleMatrix.matrix
  tail := tail
  dims := dims
  publicWords := publicWords
  writes := writes
  sizes := M7Field.fieldWidths Regev.scheme
  images := M7Field.fieldValidity Regev.scheme
  matrixCode := M7SampleMatrix.matrixCode
  tailCode := ⟨tailWidth, M7Field.valid_full tailWidth tailFull⟩
  challenge := M7SampleMatrix.challengeCode
  read := read
  alg := M7Field.algebra Regev.scheme
  crypt := M7Field.crypto
  odd := M7Field.odd Regev.scheme
  index := M7Field.checkIndex Regev.scheme
  localWidths := M7Field.localWidths Regev.scheme
  messageFull := M7Field.messageFull Regev.scheme
  cold := M7SampleDefaults.coldDefault
  key := M7SampleDefaults.key Regev.scheme
  pad := M7SampleDefaults.pad Regev.scheme
  keygen := M7SampleDefaults.keygen Regev.scheme
  seed := M7SampleDefaults.seed Regev.scheme
  outSeed := M7SampleDefaults.outSeed Regev.scheme
  sender := sender
  passive := passive
  err := fun _ => 0
  small := negligible_zero
  senderError := senderError
  passiveError := passiveError

def mask : M6PassiveQPT.MaskTails I.hide tail :=
  M7Field.maskTails Regev.scheme (statistical Regev.scheme)

theorem matrixLaw (k : ℕ) :
    (M6Sender.realRow (I.key k)).map (M7SampleMatrix.format.codec k) =
      LWE.publicMatrixLaw (n k) (samples k) (Regev.sampledNoise k) :=
  M7SampleMatrix.law k (I.key k) (ProbComp.eval_uniform (FS.Growing38.Bits (kcSize k)))

end EchoOT.BatchOT.Global.M7SampleAssembly
