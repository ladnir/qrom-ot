import QromOT.Grouped.Certified.Controller.FetchAux.Read
import QromOT.Grouped.Certified.Controller.FetchAux.Decode
import QromOT.Grouped.Certified.Compile.Gather

/-! # X3r: the simulator's coherent fetcher

`simFetch sid : SimFetcher Sid` implements the controller's typed coherent read
`simTyped sid` (X3t, `TypedAux/Call.lean`) by one uniform word program, the analogue of the
binary `SimQPT` read (`Efficiency/Simulator/Read.lean`, `HonestQPTReadWord.packedRead`):

* `simRun sid (p, w)`: load `sessionWord ++ w ++ 0^width` into the scratch register
  `0 … gate - 1`, call the setup evaluation channel with the adversary origin and the lent
  positions, measure, clear, and read the answer register by `ansDecode` (the prefix selected
  by the purpose tag of `w`, `FetchAux/Decode.lean`);
* `simRun_ppt`: polynomial time (`readPort_ppt`, `map_with`);
* `simRun_exact`: on the fetch word of `x`, the value word of `simTyped sid p x`. The typed read is
  the D0b decoder `(encoding k).decode` on the lowered stamped read (`simTyped_eq`), whose word
  form is `readPort` (`lower_stampedRead`, `FetchAux/Read.lean`), and `ansDecode` is the word form
  of the decoder (`ansDecode_decode`, by `encoding_decode_word`).

`simFetch_typed` holds by `rfl`, `simFetch_orders` by D0's `Fetcher.orders`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open QromOT.BatchOT.Global.BasisGates (readPort readPort_ppt)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open SimFetch

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- **The word program of the controller's coherent read** at `(p, w)`. -/
def simRun (a : PPTParam 2 × List Bool) : FunctionOracleComp (SimOp Sid) (List Bool) :=
  ansDecode a.1.secParam a.2 <$> readPort (Ch := (simWords (Sid := Sid)).Channel) (.inr false)
    (encProd encBits (encList encUnary)
      (evalWord Sid, List.range (gateWidth (Sid := Sid) a.1.secParam)))
    (List.range (gateWidth (Sid := Sid) a.1.secParam))
    (encoding (Sid := Sid) a.1.secParam).address.width
    (word Global.Session.wire sid ++ a.2 ++
      List.replicate (encoding (Sid := Sid) a.1.secParam).width false)

/-- **Exactness**: on the fetch word of `x`, the word program returns the value word of the
typed coherent read. -/
theorem simRun_exact (p : PPTParam 2) (x : (shape p.secParam).Address) :
    simRun sid (p, fetchWord p.secParam x) = valueWord p.secParam x <$> simTyped sid p x := by
  have h : valueWord p.secParam x ∘ (encoding (Sid := Sid) p.secParam).decode x =
      ansDecode p.secParam (fetchWord p.secParam x) ∘ List.ofFn :=
    funext fun m => (ansDecode_decode p.secParam x m).symm
  rw [simTyped_eq, ← comp_map, h, comp_map]
  have e := lower_stampedRead sid p.secParam p.replyBound x
  rw [address_fetchWord] at e
  exact (congrArg (fun z => ansDecode p.secParam (fetchWord p.secParam x) <$> z) e).symm

/-- **The word program is polynomial time.** -/
theorem simRun_ppt :
    IsOraclePPTOn (encProd (encPPTParam 2) encBits) encBits (simRun (Sid := Sid) sid) := by
  have hk : ComputableInPolyTime (fun a : PPTParam 2 × List Bool => a.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun a : PPTParam 2 × List Bool => a.2)
      (encProd (encPPTParam 2) encBits) encBits := snd _ _
  have ha : ComputableInPolyTime
      (fun a : PPTParam 2 × List Bool => (encoding (Sid := Sid) a.1.secParam).address.width)
      (encProd (encPPTParam 2) encBits) encUnary := (encoding_addressWidth_ppt (Sid := Sid)).comp hk
  have hb : ComputableInPolyTime
      (fun a : PPTParam 2 × List Bool => (encoding (Sid := Sid) a.1.secParam).width)
      (encProd (encPPTParam 2) encBits) encUnary := (encoding_width_ppt (Sid := Sid)).comp hk
  have hr : ComputableInPolyTime
      (fun a : PPTParam 2 × List Bool => List.range (gateWidth (Sid := Sid) a.1.secParam))
      (encProd (encPPTParam 2) encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp ((encoding_gate_ppt (Sid := Sid)).comp hk)
  have hreq : ComputableInPolyTime
      (fun a : PPTParam 2 × List Bool => encProd encBits (encList encUnary)
        (evalWord Sid, List.range (gateWidth (Sid := Sid) a.1.secParam)))
      (encProd (encPPTParam 2) encBits) encBits :=
    ((ComputableInPolyTime.const (encOut := encBits) (evalWord Sid)).prod hr).encoding_comp
  have hinit := bitsAppend (bitsAppend (const (word Global.Session.wire sid)) hw)
    ((bitsReplicate false).comp hb)
  have hdec := ansDecode_ppt.comp ((hk.comp (fst _ encBits)).prod
    ((hw.comp (fst _ encBits)).prod (snd _ encBits)))
  exact (readPort_ppt (Ch := (simWords (Sid := Sid)).Channel) (.inr false) hreq hr ha hinit).map_with
    hdec

/-- **X3r: the simulator's coherent fetcher.** -/
def simFetch : SimFetcher Sid where
  typed := simTyped sid
  run := simRun sid
  ppt := simRun_ppt sid
  exact := simRun_exact sid

/-- **X3r**: the typed reads of `simFetch` are the controller's coherent reads. -/
theorem simFetch_typed : (simFetch sid).typed = simTyped sid := rfl

/-- The gather orders of `simFetch` (D0, `Fetcher.orders`). -/
theorem simFetch_orders : (simFetch sid).Orders := Fetcher.orders _

end QromOT.BatchOT.Grouped.Lattice.FourWay
