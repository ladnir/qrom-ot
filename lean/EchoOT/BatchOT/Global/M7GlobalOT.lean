import EchoOT.BatchOT.Global.M6GlobalOT
import EchoOT.BatchOT.Global.M7GatesDispatch
import EchoOT.BatchOT.Global.M7GatesEntry
import EchoOT.BatchOT.Global.M7RateDims
import EchoOT.BatchOT.Global.M7Rates
import EchoOT.BatchOT.Global.M7Gaussian
import EchoOT.BatchOT.Global.M7SampleAssembly

/-!
# Authenticated global OT from quantum-advice Gaussian decision LWE

The parameter family grows with the security parameter. Both reductions use
the very same matrix law. The Gaussian in the assumption is untruncated.
The protocol draws bounded errors from a finite random tape.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EchoOT.BatchOT.Global.M7

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq M6Profile M6NetworkCodecs M6NetworkPorts M6StrictDefault
open Turing.MultiTapeTM DepWordInterface
open FS.Growing38 M7Sample

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)

theorem publicWords (R : Row) :
    M6Fixed.PublicWords Session.wire.enc (M7Gates.coord R) sid where
  addr := M7RateWidths.address R Sid
  ans := M7RateWidths.answer R
  route := M7Gates.route_ppt R sid
  encode := M7Gates.encode_ppt R Sid
  valid := M7Gates.entryValid R sid

def fields :=
  M7SampleAssembly.reductionFields sid Session.wire.enc (M7Gates.coord Regev.scheme)
    (M7RateDims.dims Regev.scheme Sid) (publicWords sid Regev.scheme)
    (M7RateWidths.writeFields Regev.scheme) (M7Field.readFields Regev.scheme sid)

def defaults := M7SampleDefaults.scalarDefaults sid (fields sid) rfl rfl

def data := realData I D sid (fields sid) (defaults sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- For any control interface of polynomial reply length, the real protocol is
strictly efficient and globally emulates ideal transfer with authenticated
programming. Both profiles admit all efficient participants at that boundary. -/
theorem gaussian_global_ot
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
      ((explicitReal D sid (LA := LA) external (data sid)).protocol k) k C)
      (M6SetupWords.words F sid) (M6HonestQPTFamily.exported D)
      (M6SetupWords.presentation F sid).lend M6HonestQPTFamily.lendCard) ∧
    Computational.Global.EmulatesOn (M6SetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external (data sid)) (ideal D sid (LA := LA) external) :=
  strict_global_ot I D sid (LA := LA) external (fields sid) (defaults sid)
    M7Sample.scalarAccuracy hcap control M7SampleAssembly.mask
    (M7Field.outSeedFull Regev.scheme) M7SampleMatrix.format Regev.sampledNoise
    M7SampleAssembly.matrixLaw (Regev.sampled_of_gaussian_lwe hard) M7Rate.rates

end EchoOT.BatchOT.Global.M7
