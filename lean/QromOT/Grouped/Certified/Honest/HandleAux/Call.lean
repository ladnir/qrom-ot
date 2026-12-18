import QromOT.Grouped.Certified.Honest.Typed
import QromOT.Grouped.Certified.Honest.Party
import QromOT.Grouped.Certified.Honest.Side
import QromOT.Grouped.Certified.Honest.HandleAux.Active
import QromOT.Grouped.Certified.Instance.RealNet

/-! # X2h: the handler call and its decoded pieces

A call of the honest handler is `(p, (channel, request word), state word)` (`Call`, encoded by
`callEnc = encHandlerCall …`, the input encoding of the `handle` field). This file decodes it:

* `netMem x`: the memory decoded from the state word (`honestCodec`'s decoder);
* `netSched x`: the schedule decoded from the request word (`rawReal`'s decoder);
* `netIndex x = (p, active (netSched x))`: the index of the coherent fetcher in a network
  activation, polynomial time by `activeWord` (`netIndex_ppt`).

The two word branches:

* `partyBranch c x`: `pure` of the X2p word step on the normalized party request and the
  normalized memory word (`partyBranch_ppt`);
* `netBranch N x`: the compiled network activation `N` (X1n, an argument), its output word
  `word (realReply.prod memory) r` split into `(reply word, memory word)` (`netBranch_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Grouped.Lattice.Certified (memoryCodeX2 Fetcher Compiled)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]

/-- The exported channels of the honest machine (party port, raw real network). -/
abbrev Channel : Type := (partyPort.words.sum rawReal.words).Channel

/-- A handler call: parameter, (channel, request word), state word. -/
abbrev Call : Type := PPTParam 2 × ((Channel × List Bool) × List Bool)

/-- The input encoding of the `handle` field. -/
abbrev callEnc : Call ↪ List Bool := encHandlerCall (encPPTParam 2) (encFinite Channel) encBits

/-! ## Projections -/

theorem call_p : ComputableInPolyTime (fun x : Call => x.1) callEnc (encPPTParam 2) := by
  unfold callEnc encHandlerCall
  fun_prop

theorem call_k : ComputableInPolyTime (fun x : Call => x.1.secParam) callEnc encUnary := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  exact hk.comp call_p

theorem call_C : ComputableInPolyTime (fun x : Call => x.1.corrupted) callEnc
    (encFinite (Finset (Fin 2))) := by
  have hc : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  exact hc.comp call_p

theorem call_tag : ComputableInPolyTime (fun x : Call => x.2.1.1) callEnc (encFinite Channel) := by
  unfold callEnc encHandlerCall
  fun_prop

theorem call_raw : ComputableInPolyTime (fun x : Call => x.2.1.2) callEnc encBits := by
  unfold callEnc encHandlerCall
  fun_prop

theorem call_state : ComputableInPolyTime (fun x : Call => x.2.2) callEnc encBits := by
  unfold callEnc encHandlerCall
  fun_prop

/-! ## Decoded memory, schedule and fetcher index -/

/-- The memory decoded from the state word (the decoder of `honestCodec`). -/
def netMem (x : Call) : (shape x.1.secParam).Memory :=
  readWord (memoryCodeX2.code x.1.secParam) (memoryCodeX2.dflt x.1.secParam) x.2.2

theorem netMem_ppt :
    ComputableInPolyTime (fun x : Call => word (memoryCodeX2.code x.1.secParam) (netMem x))
      callEnc encBits := by
  refine ((normalize_ppt memoryCodeX2.code memoryCodeX2.dflt memoryCodeX2.valid
    memoryCodeX2.dflt_ppt).comp (call_k.prod call_state)).of_enc_eq fun x => ?_
  rfl

/-- The schedule decoded from the request word (the decoder of `rawReal`). -/
def netSched (x : Call) : (shape x.1.secParam).Schedule :=
  rawReal.words.decodeQuery x.1.secParam () x.2.1.2

theorem netSched_word (x : Call) :
    word (Wire.schedule x.1.secParam) (netSched x) =
      rawReal.words.requestNormalize x.1.secParam () x.2.1.2 := rfl

theorem netSched_ppt :
    ComputableInPolyTime (fun x : Call => word (Wire.schedule x.1.secParam) (netSched x))
      callEnc encBits := by
  refine (Wire.rawReal_norm.request.comp (call_k.prod ((const ()).prod call_raw))).of_enc_eq
    fun x => ?_
  rfl

/-- The index of the coherent fetcher in a network activation: the active origin. -/
def netIndex (x : Call) : PPTParam 2 × Fin 2 := (x.1, active (netSched x))

theorem netIndex_ppt :
    ComputableInPolyTime netIndex callEnc (encProd (encPPTParam 2) (encFinite (Fin 2))) := by
  have ha : ComputableInPolyTime (fun x : Call => active (netSched x)) callEnc
      (encFinite (Fin 2)) := by
    refine (activeWord_lift netSched_ppt).of_enc_eq (g := fun x : Call => active (netSched x))
      fun x => ?_
    show encFinite (Fin 2) (active (netSched x)) =
      encFinite (Fin 2) (activeWord (word (Wire.schedule x.1.secParam) (netSched x)))
    rw [activeWord_exact]
  exact call_p.prod ha

/-! ## The party branch -/

/-- The party branch: the X2p word step on the normalized request and memory words. -/
def partyBranch (c : partyPort.words.Channel) (x : Call) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
      (List Bool × List Bool) :=
  pure (HonestParty.wordStep (x.1.secParam, x.1.corrupted,
    partyPort.words.requestNormalize x.1.secParam c x.2.1.2,
    word (memoryCodeX2.code x.1.secParam) (netMem x)))

omit [DecidableEq Sid] in
theorem partyBranch_ppt [Finite (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)]
    (c : partyPort.words.Channel) :
    IsOraclePPTOn callEnc (encProd encBits encBits) (partyBranch (Sid := Sid) c) := by
  have hreq : ComputableInPolyTime
      (fun x : Call => partyPort.words.requestNormalize x.1.secParam c x.2.1.2) callEnc encBits := by
    refine (Wire.party_norm.request.comp (call_k.prod ((const c).prod call_raw))).of_enc_eq
      fun x => ?_
    rfl
  have hin : ComputableInPolyTime
      (fun x : Call => ((x.1.secParam, x.1.corrupted,
        partyPort.words.requestNormalize x.1.secParam c x.2.1.2,
        word (memoryCodeX2.code x.1.secParam) (netMem x)) : HonestParty.Input))
      callEnc HonestParty.inputEnc :=
    call_k.prod (call_C.prod (hreq.prod netMem_ppt))
  exact (HonestParty.wordStep_ppt.comp hin).isOraclePPTOn

end QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
