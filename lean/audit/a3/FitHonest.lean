import QromOT.Grouped.Certified
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The wire positions of the scratch register. -/
def honestOwn : ∀ k, WirePos ((encoding (Sid := Sid) k).Scratch) :=
  fun _ => Fin.valEmbedding

/-- X2f fit: everything but `handle` is delivered. -/
def honest_cert_fit
    (handle : IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (partyPort.words.sum rawReal.words).Channel) encBits)
      (encProd encBits encBits)
      (fun x => qWordHandleDep (fun k C => Quantum.GlobalPort.bindTarget
          ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
        (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words)
        (setupPort (Sid := Sid)).lend (DepWordInterface.lendSum partyPort.lend rawReal.lend)
        honestOwn (honestCodec encoding sid setupPort (LA := LA) external partyPort)
        x.1 x.2.1 x.2.2)) :
    DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
      ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
    (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
    (DepWordInterface.lendSum partyPort.lend rawReal.lend) where
  codec := honestCodec encoding sid setupPort (LA := LA) external partyPort
  own := honestOwn
  init := honest_init_codec sid external _ (fun _ _ _ => rfl)
  handle := handle
  normalize := honest_normalize encoding sid setupPort external partyPort
  lendCard := honest_lendCard
  growth := honestGrowth
  growth_poly := honestGrowth_poly
  preserve := honest_preserve encoding sid setupPort external partyPort rawReal honestOwn
  elementary := honest_elementary encoding sid setupPort external partyPort

end QromOT.BatchOT.Grouped.Lattice.FourWay

#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.honest_cert_fit
