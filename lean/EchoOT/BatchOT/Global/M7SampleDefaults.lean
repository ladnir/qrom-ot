import EchoOT.BatchOT.Global.M7Sample
import EchoOT.BatchOT.Global.M7SampleDefaultWord
import EchoOT.BatchOT.Global.M6StrictDefaultReal

/-! Initializer defaults for the native Regev reduction fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EchoOT.BatchOT.Global.M7SampleDefaults

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq FS.Growing38
open M6FixedCodec M6Profile
open M7Sample (F I D T)

def tailDefault : DefaultWord M7Sample.tail := bits vSize_ppt

def coldDefault :
    DefaultWord (fun k => honestCoins (F k) (T k) (D k) (M7Sample.tail k)) :=
  cold Regev.scheme tailDefault

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, EchoOT.BatchOT.M6Hash.Codecs (F k)}
  {port : M6Sender.KeyReplyPort F}

def scalarDefaults (r : ReductionFields I D sid port sidCode coords)
    (ht : r.tapes = T) (hl : r.tail = M7Sample.tail) :
    M6StrictDefault.ScalarDefaults I D sid r where
  label := labelDefault Regev.scheme
  odd := by rw [ht]; exact odd Regev.scheme
  salt := salt Regev.scheme
  offset := offset Regev.scheme
  encryption := by rw [ht]; exact encryption Regev.scheme
  outSalt := outSalt Regev.scheme
  tail := by rw [hl]; exact tailDefault
  message := message Regev.scheme

end EchoOT.BatchOT.Global.M7SampleDefaults
