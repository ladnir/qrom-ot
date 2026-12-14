import QromOT.Regev.Sampling.Basic
import QromOT.Regev.Sampling.DefaultWord
import QromOT.Efficiency.Realization.DefaultReal

/-! Initializer defaults for the native Regev reduction fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace QromOT.BatchOT.Global.RegevSampleDefaults

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq FS.Growing
open CertifiedFixedCodec CertifiedProfile
open RegevSample (F I D T)

def tailDefault : DefaultWord RegevSample.tail := bits vSize_ppt

def coldDefault :
    DefaultWord (fun k => honestCoins (F k) (T k) (D k) (RegevSample.tail k)) :=
  cold Regev.scheme tailDefault

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, QromOT.BatchOT.CertifiedHash.Codecs (F k)}
  {port : CertifiedSender.KeyReplyPort F}

def scalarDefaults (r : ReductionFields I D sid port sidCode coords)
    (ht : r.tapes = T) (hl : r.tail = RegevSample.tail) :
    CertifiedStrictDefault.ScalarDefaults I D sid r where
  label := labelDefault Regev.scheme
  odd := by rw [ht]; exact odd Regev.scheme
  salt := salt Regev.scheme
  offset := offset Regev.scheme
  encryption := by rw [ht]; exact encryption Regev.scheme
  outSalt := outSalt Regev.scheme
  tail := by rw [hl]; exact tailDefault
  message := message Regev.scheme

end QromOT.BatchOT.Global.RegevSampleDefaults
