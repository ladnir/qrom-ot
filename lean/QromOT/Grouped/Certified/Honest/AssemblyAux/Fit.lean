import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Grouped.Certified.Honest.Side
import QromOT.Grouped.Certified.Honest.Init

/-! # X2f0: the honest certificate from its `handle` field

`honest_cert_fit` (moved in from the scratch file `audit/a3/FitHonest.lean`): every field of the
honest certificate of `honest_certificateL` (`Honest/Main.lean`) but `handle` is delivered
(X2e `Honest/Side.lean`, X2i `Honest/Init.lean`), with wire positions
`own := fun _ => Fin.valEmbedding` (the `own` of X2h's `honest_handle`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X2f fit**: the honest certificate from its `handle` field (with
`own := fun _ => Fin.valEmbedding`); every other field is delivered. -/
def honest_cert_fit
    (handle : IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (partyPort.words.sum rawReal.words).Channel) encBits)
      (encProd encBits encBits)
      (fun x => qWordHandleDep (fun k C => Quantum.GlobalPort.bindTarget
          ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
        (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words)
        (setupPort (Sid := Sid)).lend (DepWordInterface.lendSum partyPort.lend rawReal.lend)
        (fun _ => Fin.valEmbedding) (honestCodec encoding sid setupPort (LA := LA) external partyPort)
        x.1 x.2.1 x.2.2)) :
    DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
      ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
    (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
    (DepWordInterface.lendSum partyPort.lend rawReal.lend) where
  codec := honestCodec encoding sid setupPort (LA := LA) external partyPort
  own := fun _ => Fin.valEmbedding
  init := honest_init_codec sid external _ (fun _ _ _ => rfl)
  handle := handle
  normalize := honest_normalize encoding sid setupPort external partyPort
  lendCard := honest_lendCard
  growth := honestGrowth
  growth_poly := honestGrowth_poly
  preserve := honest_preserve encoding sid setupPort external partyPort rawReal
    (fun _ => Fin.valEmbedding)
  elementary := honest_elementary encoding sid setupPort external partyPort

end QromOT.BatchOT.Grouped.Lattice.FourWay
