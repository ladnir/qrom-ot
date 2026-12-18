import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Grouped.Certified.Instance.IdealNet
/-! # X3: controller QPT certificate and state bound (L3; STUB)

The elementary controller `controllerL encoding sid k` (`CertifiedSimLowerExec.lowerScoped` of
`(encoding k).controller sid (enc k) (key k)`, see `Lowered.lean`) with its routing access
imports the routed ideal network and the setup words and exports the routed real network
(the hypotheses `s` and `bounded` of `emulates_of_testsL` at the concrete ports).
-/noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
/-- L3: the certificate of the elementary controller (owned by X3). -/
def controller_certificateL :
    ControllerCertL encoding sid setupPort (LA := LA) external partyPort rawReal rawIdeal
      routedReal routedIdeal := sorry

/-- L3: the elementary controller states have polynomially bounded codes (owned by X3). -/
theorem controller_boundedL : ∃ size : PPTParam 2 → ℕ,
    PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
    ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL (encoding (Sid := Sid)) sid p.secParam)) p.secParam p.corrupted).State),
      (((controller_certificateL sid external).codec p.secParam p.corrupted).enc st).length ≤
        size p := sorry

end QromOT.BatchOT.Grouped.Lattice.FourWay