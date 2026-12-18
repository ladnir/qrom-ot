import QromOT.Grouped.Certified.Controller.Codec
import QromOT.Grouped.Certified.Controller.Init
import QromOT.Grouped.Certified.Controller.Side
import QromOT.Grouped.Certified.Controller.Passive
import QromOT.Grouped.Certified.Controller.Sender
import QromOT.Grouped.Certified.Controller.Receiver
import QromOT.Grouped.Certified.Controller.Mail

/-! # X3f0: the controller certificate, assembled down to its fetcher and sender programs

`controller_certificate_of F hF hO P` is a transparent `def` of the type of
`controller_certificateL` (`Controller/Main.lean`), for every coherent fetcher `F`
(`F.typed = simTyped sid`) with the gather orders `hO : F.Orders` and the D0 sender programs
`P : SenderPrograms`:

* `codec := controllerCodec encoding sid` (X3s2), `init` (X3i), `normalize`, `lendCard`, `growth`,
  `preserve`, `elementary` (X3e), with `own := fun _ => Fin.valEmbedding`;
* `handle` by `controller_handle_from_cases` of the four branches: X3h0 `passive_branch_cert`
  (`∅`), X3h2 `sender_branch` (`{0}`), X3h1 `receiver_branch` (`{1}`), X3m `full_branch_ppt`
  (`univ`).

`controller_bounded_of` is the body of `controller_boundedL` with `controller_certificateL`
replaced by `controller_certificate_of F hF hO P`: its codec is `controllerCodec encoding sid`
by definition, so it is `controllerCodec_boundedL sid`.

With X3r's `simFetch sid`, `simFetch_typed sid`, D0's `Fetcher.orders` and X1s2's `senderPrograms`,
`controller_certificateL` and `controller_boundedL` (`Controller/Main.lean`) are one application
each.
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
open CtrlSender (SenderPrograms)
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X3f0**: the certificate of the elementary controller (the type of
`controller_certificateL`), for every coherent fetcher with orders and the D0 sender programs.
A transparent `def` with `codec := controllerCodec encoding sid`. -/
def controller_certificate_of (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders)
    (P : SenderPrograms) :
    ControllerCertL encoding sid setupPort (LA := LA) external partyPort rawReal rawIdeal
      routedReal routedIdeal where
  codec := controllerCodec encoding sid
  own := fun _ => Fin.valEmbedding
  init := controller_initL sid
  handle := controller_handle_from_cases encoding sid setupPort external partyPort rawReal
    rawIdeal routedReal routedIdeal (fun _ => Fin.valEmbedding)
    (ControllerPassive.passive_branch_cert sid external F hF hO)
    (CtrlSender.sender_branch sid external F hF hO P)
    (CtrlReceiver.receiver_branch sid external F hF hO)
    (full_branch_ppt encoding sid setupPort external partyPort rawReal rawIdeal routedIdeal
      (fun _ => Fin.valEmbedding))
  normalize := controller_normalize encoding sid
  lendCard := controller_lendCard
  growth := controllerGrowth
  growth_poly := controllerGrowth_poly
  preserve := controller_preserve encoding sid setupPort external partyPort rawReal rawIdeal
    routedReal routedIdeal (fun _ => Fin.valEmbedding)
  elementary := controller_elementary encoding sid

/-- **X3f0**: the body of `controller_boundedL` with `controller_certificateL` replaced by
`controller_certificate_of F hF hO P`. -/
theorem controller_bounded_of (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders)
    (P : SenderPrograms) : ∃ size : PPTParam 2 → ℕ,
    PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
    ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL (encoding (Sid := Sid)) sid p.secParam)) p.secParam p.corrupted).State),
      (((controller_certificate_of sid external F hF hO P).codec p.secParam p.corrupted).enc
        st).length ≤ size p :=
  controllerCodec_boundedL sid

end QromOT.BatchOT.Grouped.Lattice.FourWay
