import QromOT.Grouped.Certified.Honest.AssemblyAux.Fit
import QromOT.Grouped.Certified.Honest.Handle
import QromOT.Grouped.Certified.Compile.Programs.Network

/-! # X2f0: the honest certificate, assembled down to its fetcher

`honest_certificate_of F hF hO` has exactly the statement of `honest_certificateL`
(`Honest/Main.lean`), for every coherent fetcher `F` (`F.typed = honestTyped sid`) with the
gather orders `hO : F.Orders`:

* the side fields and `init` by `honest_cert_fit` (`AssemblyAux/Fit.lean`);
* `handle` by X2h's `honest_handle` at the X1n program `Compiled.network` over
  `F.comap callEnc netIndex netIndex_ppt` (orders `hO.comap _ _ _`).

With X2r's `honestFetch sid`, `honestFetch_typed sid` and D0's `Fetcher.orders`,
`honest_certificateL` (`Honest/Main.lean`) is
`honest_certificate_of sid external (honestFetch sid) (honestFetch_typed sid) (Fetcher.orders _)`.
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
open HonestHandle
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X2f0**: the statement of `honest_certificateL`, for every coherent fetcher with orders. -/
theorem honest_certificate_of (F : HonestFetcher Sid) (hF : F.typed = honestTyped sid)
    (hO : F.Orders) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend)) :=
  ⟨honest_cert_fit sid external
    (honest_handle sid external F hF
      (Compiled.network (F.comap callEnc netIndex netIndex_ppt) (hO.comap _ _ _) call_k
        (fun x => x.1.corrupted) call_C netSched netSched_ppt netMem netMem_ppt))⟩

end QromOT.BatchOT.Grouped.Lattice.FourWay
