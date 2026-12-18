import QromOT.Grouped.Certified
import QromOT.Efficiency.Execution.Real
import QromOT.Efficiency.Simulator.Link.LowerExec
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal
open Turing.MultiTapeTM

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)
variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
variable (party : PartyPort)
variable (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))

/-- The elementary real family: constant-XOR loads are replaced by X flips. -/
def realL : Computational.Global.Family (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork where
  reg k _ := (E k).Scratch
  protocol k := QromOT.BatchOT.Global.CertifiedRealExec.lowerProtocol ((E k).real sid (enc k) (key k))

/-- The elementary controller. -/
def controllerL (k : ℕ) : (E k).Controller sid :=
  QromOT.BatchOT.Global.CertifiedSimLowerExec.lowerScoped ((E k).controller sid (enc k) (key k))

def simulatorL (A : Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork) :
    Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) idealNetwork :=
  fun k => Global.AuthenticatedAbsorb.compSim (A k) (controllerL E sid k)

theorem run_realL (A) (C)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (k : ℕ) (z : List Bool) :
    Computational.Global.run (setup E sid port) (realL E sid port (LA := LA) external party) A C Z k z =
    Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k z :=
  QromOT.BatchOT.Global.CertifiedRealExec.exec_eq ((E k).real sid (enc k) (key k)) (E k).setup (A k) C (Z k) k z

theorem run_simulatorL (A) (C)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (k : ℕ) (z : List Bool) :
    Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
      (simulatorL E sid port external party A) C Z k z =
    Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
      (simulator E sid port external party A) C Z k z :=
  QromOT.BatchOT.Global.CertifiedSimLowerExec.exec_eq ((E k).controller sid (enc k) (key k)) (A k) (E k).setup
    ((E k).ideal sid) C (Z k) k z

/-- The corrected honest-certificate statement. -/
def HonestCertL (port : SetupPort E) (party : PartyPort) (raw : RawPort realNetwork) : Prop :=
  Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((realL E sid port (LA := LA) external party).protocol k) k C)
  port.words (party.words.sum raw.words) port.lend
  (DepWordInterface.lendSum party.lend raw.lend))

/-- The corrected controller-certificate type. -/
abbrev ControllerCertL := DepQPTCertificate
    (fun k C => (Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C)
    ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
    (realRouted (LA := LA) external party raw rwords).words
    (DepWordInterface.lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
    (realRouted (LA := LA) external party raw rwords).lend

open DepWordInterface in
theorem simulatorL_eligible
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (s : ControllerCertL E sid port external party raw iraw rwords iwords)
    (norm : port.words.UniformNormalization)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam 2 × (port.words.Channel × List Bool) =>
        port.card x.1.secParam (port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam 2) (encProd (encFinite port.words.Channel) encBits)) encUnary)
    (cap : Polynomial ℕ)
    (fits : ∀ k q r, (((realRouted (LA := LA) external party raw rwords).words.sum port.words).reply k q r).length ≤ cap.eval k)
    (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL E sid p.secParam)) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target E sid port (LA := LA) external party iraw iwords).Eligible
      (simulatorL E sid port external party A) := by
  obtain ⟨⟨a⟩,-⟩ := hA
  exact ⟨⟨QromOT.BatchOT.Global.CertifiedGlobalComp.certificate (d := deployment E sid port) (N := realNetwork) (M := idealNetwork) A
    (fun k => controllerL E sid k)
    (realRouted (LA := LA) external party raw rwords)
    (idealRouted (LA := LA) external party iraw iwords) a s norm cardCost cap fits size hsize bounded⟩, trivial⟩

end QromOT.BatchOT.Grouped.Lattice.Certified
