import QromOT.Efficiency.Execution.GlobalOT
import QromOT.Regev.Oracle.Dispatch
import QromOT.Regev.Oracle.Entry
import QromOT.Regev.Bounds.Dims
import QromOT.Regev.Bounds.Negligibility
import QromOT.Regev.Gaussian
import QromOT.Regev.Sampling.Assembly

/-!
# Authenticated global OT from quantum-advice Gaussian decision LWE

The parameter family grows with the security parameter. Both reductions use
the very same matrix law. The Gaussian in the assumption is untruncated.
The protocol draws bounded errors from a finite random tape.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace QromOT.BatchOT.Global.RegevInstance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedStrictDefault
open Turing.MultiTapeTM DepWordInterface
open FS.Growing RegevSample

variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)

theorem publicWords (R : Row) :
    CertifiedFixed.PublicWords Session.wire.enc (RegevGates.coord R) sid where
  addr := RegevRateWidths.address R Sid
  ans := RegevRateWidths.answer R
  route := RegevGates.route_ppt R sid
  encode := RegevGates.encode_ppt R Sid
  valid := RegevGates.entryValid R sid

def fields :=
  RegevSampleAssembly.reductionFields sid Session.wire.enc (RegevGates.coord Regev.scheme)
    (RegevRateDims.dims Regev.scheme Sid) (publicWords sid Regev.scheme)
    (RegevRateWidths.writeFields Regev.scheme) (RegevField.readFields Regev.scheme sid)

def defaults := RegevSampleDefaults.scalarDefaults sid (fields sid) rfl rfl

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
      (CertifiedSetupWords.words F sid) (HonestQPTFamily.exported D)
      (CertifiedSetupWords.presentation F sid).lend HonestQPTFamily.lendCard) ∧
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external (data sid)) (ideal D sid (LA := LA) external) :=
  strict_global_ot I D sid (LA := LA) external (fields sid) (defaults sid)
    RegevSample.scalarAccuracy hcap control RegevSampleAssembly.mask
    (RegevField.outSeedFull Regev.scheme) RegevSampleMatrix.format Regev.sampledNoise
    RegevSampleAssembly.matrixLaw (Regev.sampled_of_gaussian_lwe hard) RegevRate.rates

end QromOT.BatchOT.Global.RegevInstance
