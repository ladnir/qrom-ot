import QromOT.Grouped.Certified.Honest.Fetch
import QromOT.Grouped.Certified.Honest.Assembly
import QromOT.Grouped.Certified.Honest.Main

/-! # X2r check: the honest certificate closes with `honestFetch`

`honest_certificate_fetch` is X2f0's `honest_certificate_of` at the honest fetcher, with D0's
`Fetcher.orders`; its statement is that of the stub `honest_certificateL` (`Honest/Main.lean`),
which the test below checks by elaborating it against `type_of% honest_certificateL …`.
-/
noncomputable section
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

/-- **The honest certificate, closed by the honest fetcher** (statement of
`honest_certificateL`). -/
theorem honest_certificate_fetch :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend)) :=
  honest_certificate_of sid external (honestFetch sid) (honestFetch_typed sid) (Fetcher.orders _)

section Test

/-- The closing term elaborates against the type of the stub `honest_certificateL`. -/
example : True := by
  have hL := honest_certificateL sid external (LA := LA)
  have _h : type_of% hL :=
    honest_certificate_of sid external (honestFetch sid) (honestFetch_typed sid) (Fetcher.orders _)
  trivial

end Test

end QromOT.BatchOT.Grouped.Lattice.FourWay
