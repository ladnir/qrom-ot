import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Grouped.Certified.Instance.IdealNet
/-! # X2: honest-party QPT certificate (L2; STUB)

The elementary honest real protocol (`realL`: `CertifiedRealExec.lowerProtocol` of
`(encoding k).real`, see `Lowered.lean`), bound to the setup port, is a dependent QPT family
importing the setup words and exporting the party port summed with the raw real network port
(`partyPort.words.sum rawReal.words`, lending `lendSum partyPort.lend rawReal.lend`).
This is exactly the first conjunct of `gaussian_global_four_way_ot`.

The unlowered `real` has no such certificate: its reads apply a wide constant-XOR gate, which
the `elementary` field forbids (`FOUR-WAY-PLAN2.md`, Appendix A).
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
/-- L2: the honest certificate for the elementary real family (owned by X2). -/
theorem honest_certificateL : Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend)) := sorry

end QromOT.BatchOT.Grouped.Lattice.FourWay