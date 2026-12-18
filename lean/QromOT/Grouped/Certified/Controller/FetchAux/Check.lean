import QromOT.Grouped.Certified.Controller.Fetch
import QromOT.Grouped.Certified.Controller.Assembly

/-! # X3r check: the controller certificate closes up to the sender programs

With `simFetch sid`, `simFetch_typed sid` and D0's `Fetcher.orders`, the X3f0 assembly
`controller_certificate_of` needs only the D0 sender programs `P : SenderPrograms` (X1s2).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimFetch
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open CtrlSender (SenderPrograms)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The controller certificate from the sender programs alone. -/
def controller_certificate_of_programs (P : SenderPrograms) :
    ControllerCertL encoding sid setupPort (LA := LA) external partyPort rawReal rawIdeal
      routedReal routedIdeal :=
  controller_certificate_of sid external (simFetch sid) (simFetch_typed sid) (Fetcher.orders _) P

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimFetch
