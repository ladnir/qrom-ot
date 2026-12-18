import QromOT.Grouped.Certified.Codes.Encoding
import QromOT.Efficiency.Oracle.Hash.Coherent

/-! # X4g1: the answer word program of the four-way caller oracle

The caller's coherent oracle in the corrupt-sender reduction answers an address word `u` of
`addressCode Sid k` (session code, 4-bit purpose tag, input code, zero padding) from two
*layers*, each a polynomial bank and an overlay:

* the **local layer** (the target session): one seeded polynomial per purpose
  (`Seeded.polyHashes`), overlaid by the patched cells (matrix cells, programmed first-packet
  cells);
* the **foreign layer** (every other session): one seeded polynomial per purpose on the session
  code followed by the input code (`Seeded.polyForeign`), overlaid by the programmed cache.

`gateEval Sid` is the word program, on the public parameter `GateData` (security parameter,
target session word, the two layers) and the address word:

1. reject invalid address words with the empty answer (the uniform validator of
   `addressCode`, `addressValidity`): an invalid address answers zero, i.e. the identity gate;
2. compare the session part with the target session word;
3. in the selected layer, scan the overlay rows (first match on the whole address word);
4. otherwise look up the bank entry by the tag word and evaluate the polynomial
   (`CertifiedHash.queryEval`) on the first `q.1.1` bits of the input (local: the input part;
   foreign: the session part followed by the input part), truncated to the answer width `q.1.2`.

Truncation and zero padding to `answerSize k` are implicit in `List.getD _ _ false`
(`CleanXor.exists_family_getD`). `gateEval_ppt`: the word program is polynomial time, so
`exists_gateCircuit` gives one uniform clean XOR circuit family `GateCircuit Sid`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedPartyUniform
open QromOT.BatchOT.Global.CertifiedNetworkPorts QromOT.BatchOT.Global.CertifiedSetupWords

/-- A polynomial bank: one query parameter (`CertifiedHash.QueryData`: input and answer widths,
modulus, coefficients) per tag word. -/
abbrev Bank := List (List Bool × QueryData)

/-- Overlay rows: address word and answer word, scanned in order (first match). -/
abbrev Rows := List (List Bool × List Bool)

/-- One table: its polynomial bank and its overlay. -/
abbrev Layer := Bank × Rows

abbrev bankEncoding : Bank ↪ List Bool := encList (encProd encBits queryEncoding)
abbrev rowsEncoding : Rows ↪ List Bool := encList (encProd encBits encBits)
abbrev layerEncoding : Layer ↪ List Bool := encProd bankEncoding rowsEncoding

/-- The public parameter of the gate: the security parameter, the target session word, the
local layer and the foreign layer. -/
abbrev GateData := (ℕ × List Bool) × (Layer × Layer)

abbrev gateEncoding : GateData ↪ List Bool :=
  encProd (encProd encUnary encBits) (encProd layerEncoding layerEncoding)

/-- The answer word of one layer at the address word `u` with tag word `tag` and polynomial
input word `x`: the first overlay row on `u`, else the polynomial of the tag's bank entry. -/
def cellEval (L : Layer) (tag x u : List Bool) : List Bool :=
  (L.2.lookup u).getD
    ((L.1.lookup tag).elim [] fun q => (queryEval (q, x.take q.1.1)).take q.1.2)

variable (Sid : Type) [Session Sid]

/-- The width of the session and tag fields of an address word. -/
abbrev headWidth : ℕ := (Session.wire (Sid := Sid)).width + BitCode.tagWidth 12

/-- **The answer word program of the caller's oracle.** -/
def gateEval (p : GateData × List Bool) : List Bool :=
  if inCode (word (addressCode Sid p.1.1.1)) p.2 then
    if sidPart Sid p.2 = p.1.1.2 then
      cellEval p.1.2.1 (tagPart Sid p.2) (p.2.drop (headWidth Sid)) p.2
    else
      cellEval p.1.2.2 (tagPart Sid p.2) (sidPart Sid p.2 ++ p.2.drop (headWidth Sid)) p.2
  else []

/-- The address width of the gate. -/
abbrev gateInput (p : GateData) : ℕ := (addressCode Sid p.1.1).width

/-- The answer width of the gate. -/
abbrev gateOutput (p : GateData) : ℕ := answerSize p.1.1

/-- The reply of the gate on address bits: the answer word, truncated or zero-padded. -/
def gateReply (p : GateData) (x : Fin (gateInput Sid p) → Bool) : Fin (gateOutput p) → Bool :=
  fun j => (gateEval Sid (p, List.ofFn x)).getD j.val false

/-! ### Polynomial time -/

variable {Sid}

theorem cellEval_ppt {α : Type} {enc : α ↪ List Bool} {L : α → Layer}
    {tag x u : α → List Bool}
    (hL : ComputableInPolyTime L enc layerEncoding) (htag : ComputableInPolyTime tag enc encBits)
    (hx : ComputableInPolyTime x enc encBits) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => cellEval (L a) (tag a) (x a) (u a)) enc encBits := by
  unfold cellEval
  have hrows := listLookup_with hL.snd' hu
  have hbank := listLookup_with hL.fst' htag
  have hq : ComputableInPolyTime (fun p : α × QueryData => p.2) (encProd enc queryEncoding)
      queryEncoding := snd _ _
  have hin : ComputableInPolyTime (fun p : α × QueryData => p.2.1.1)
      (encProd enc queryEncoding) encUnary := hq.fst'.fst'
  have hout : ComputableInPolyTime (fun p : α × QueryData => p.2.1.2)
      (encProd enc queryEncoding) encUnary := hq.fst'.snd'
  have hxq : ComputableInPolyTime (fun p : α × QueryData => (x p.1).take p.2.1.1)
      (encProd enc queryEncoding) encBits :=
    bitsTakeWithInput (hx.comp (fst _ _)) hin
  have hbody : ComputableInPolyTime
      (fun p : α × QueryData => (queryEval (p.2, (x p.1).take p.2.1.1)).take p.2.1.2)
      (encProd enc queryEncoding) encBits :=
    bitsTakeWithInput (polyTime_queryEval.comp (hq.prod hxq)) hout
  exact optionGetDWithInput hrows (optionElimWithInput hbank (const []) hbody)

variable (Sid) in
/-- **The answer word program is polynomial time.** -/
theorem gateEval_ppt :
    ComputableInPolyTime (gateEval Sid) (encProd gateEncoding encBits) encBits := by
  unfold gateEval
  have hp : ComputableInPolyTime (fun p : GateData × List Bool => p.1)
      (encProd gateEncoding encBits) gateEncoding := fst _ _
  have hu : ComputableInPolyTime (fun p : GateData × List Bool => p.2)
      (encProd gateEncoding encBits) encBits := snd _ _
  have hk : ComputableInPolyTime (fun p : GateData × List Bool => p.1.1.1)
      (encProd gateEncoding encBits) encUnary := hp.fst'.fst'
  have hs : ComputableInPolyTime (fun p : GateData × List Bool => p.1.1.2)
      (encProd gateEncoding encBits) encBits := hp.fst'.snd'
  have hloc : ComputableInPolyTime (fun p : GateData × List Bool => p.1.2.1)
      (encProd gateEncoding encBits) layerEncoding := hp.snd'.fst'
  have hfor : ComputableInPolyTime (fun p : GateData × List Bool => p.1.2.2)
      (encProd gateEncoding encBits) layerEncoding := hp.snd'.snd'
  have hvalid : ComputableInPolyTime
      (fun p : GateData × List Bool => inCode (word (addressCode Sid p.1.1.1)) p.2)
      (encProd gateEncoding encBits) encBool :=
    (addressValidity Sid).comp (hk.prod hu)
  have hsid := (sidPart_ppt Sid).comp hu
  have htag := (tagPart_ppt Sid).comp hu
  have hrest : ComputableInPolyTime (fun p : GateData × List Bool => p.2.drop (headWidth Sid))
      (encProd gateEncoding encBits) encBits := bitsDropWithInput hu (const _)
  have heq : ComputableInPolyTime
      (fun p : GateData × List Bool => decide (sidPart Sid p.2 = p.1.1.2))
      (encProd gateEncoding encBits) encBool := hsid.decide_eq' hs
  have h := ite' hvalid (ite' heq (cellEval_ppt hloc htag hrest hu)
    (cellEval_ppt hfor htag (bitsAppend hsid hrest) hu)) (const [])
  convert h using 1
  funext p
  simp only [decide_eq_true_eq, Function.comp_apply]

variable (Sid) in
/-- The clean XOR circuit family of the caller's oracle. -/
abbrev GateCircuit :=
  CleanXor.Family gateEncoding (gateInput Sid) gateOutput (gateReply Sid)

theorem gateInput_ppt : ComputableInPolyTime (gateInput Sid) gateEncoding encUnary :=
  (addressWidth_ppt Sid).comp ((fst _ _).fst')

theorem gateOutput_ppt : ComputableInPolyTime gateOutput gateEncoding encUnary :=
  answerSize_ppt.comp ((fst _ _).fst')

variable (Sid) in
/-- **One uniform clean XOR circuit family computes the caller's oracle.** -/
theorem exists_gateCircuit : Nonempty (GateCircuit Sid) :=
  CleanXor.exists_family_getD gateInput_ppt gateOutput_ppt (gateEval_ppt Sid)

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
