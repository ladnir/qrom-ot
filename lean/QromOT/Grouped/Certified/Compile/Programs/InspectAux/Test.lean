import QromOT.Grouped.Certified.Compile.Programs.Inspect
import QromOT.Grouped.Certified.Controller.Assembly

/-! # X1s2: the controller certificate's program argument closes

`controller_certificate_of sid external F hF hO senderPrograms` elaborates for an arbitrary
coherent fetcher with the gather orders: `senderPrograms` (`Compile/Programs/Inspect.lean`) is
the D0 bundle `CtrlSender.SenderPrograms` the corrupt-sender branch takes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.InspectTest
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The controller certificate at the X1s2 sender programs, for an arbitrary fetcher. -/
example (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders) :
    ControllerCertL encoding sid setupPort (LA := LA) external partyPort rawReal rawIdeal
      routedReal routedIdeal :=
  controller_certificate_of sid external F hF hO senderPrograms

end QromOT.BatchOT.Grouped.Lattice.FourWay.InspectTest

#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.senderPrograms
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.Compiled.inspect
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux.writesReq_exact
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux.writesReq_ppt
#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.controller_certificate_of
