import QromOT.Efficiency.Sampling.SenderPatch

/-! # Classical table reads inside the reduction

The private party can read the patched bank directly. Its replies use the
same algorithm as the coherent gate before adding foreign program history.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid)

open CertifiedFixed FS AuthReceiverReplay CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
variable (c : ∀ k, BitCode (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)))
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
    {X : Type} {enc : X ↪ List Bool}
    {k : X → ℕ} {st msg : X → List Bool}

open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords

open SessionRouting

theorem paddedList (n : ℕ) (l : List Bool) :
    SimQPT.answerPrefix n l = List.ofFn (BitString.ofList n l) := by
  apply List.ext_getElem
  · simp [SimQPT.answerPrefix]
  intro j h₁ h₂
  simp only [SimQPT.answerPrefix,List.getElem_take,List.getElem_ofFn,BitString.ofList]
  by_cases hz : j < l.length
  · simp [List.getElem?_eq_getElem hz,List.getElem_append_left hz,List.getD]
  · have hge : l.length ≤ j := Nat.le_of_not_gt hz
    simp [List.getElem?_eq_none hge,List.getElem_append_right hge,List.getD]

def tableReader (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (p : DoubleParameters ℕ) (a : List Bool) :=
  List.ofFn (BitString.ofList (B (F p.1.1.1)) (replayWord (Sid := fun _ => Sid) (s := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) (p.1,a)))

theorem tableReader_ppt (u : PublicWords sidCode coords sid)
    {p : X → DoubleParameters ℕ} (hp : ComputableInPolyTime p enc (doubleEncoding encUnary)) :
    ComputableInPolyTime (fun x : X × List Bool => tableReader sid sidCode coords (p x.1) x.2)
      (encProd enc encBits) encBits := by
  have h : ComputableInPolyTime (fun x => (p x).1) enc (replayEncoding encUnary) :=
    (fst (replayEncoding encUnary) encBits).comp hp
  have hj := (fst encUnary (encList queryEncoding)).comp
    ((fst (encodeWidthFamily encUnary) encBits).comp h)
  have hw := (polyTime_replayWord (Sid := fun _ => Sid) (s := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) u.addr u.ans u.route u.encode).comp
    ((h.comp (fst enc encBits)).prod (snd enc encBits))
  simp only [tableReader,← paddedList]
  exact (SimQPT.answerPrefix_ppt (u.ans.comp hj)).comp ((fst enc encBits).prod hw)

def senderTable (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) :=
  deckTables (S := fun _ => Sid) (s := fun _ => s)
    (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
    k (parseHeader port k w) (senderLocal c d k w).1

theorem senderReader_eq (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) (x : Key (F k)) :
    tableReader sid sidCode coords (senderDescriptor sid c d port sidCode coords k w)
      (List.ofFn (encodeAddress sid x)) =
    List.ofFn (encodeAnswer (Sid := Sid) x
      (readTables (senderTable sid c d port sidCode coords k w) (sid,x))) := by
  have h := congrFun (senderReplay_correct (S := fun _ => Sid) (b := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) k (parseHeader port k w)
    (senderLocal c d k w).1) (encodeAddress sid x)
  rw [← answer_native] at h
  simp only [Quantum.ProgrammableRO.State.answer,CompressedOracle.typedTableAnswer,
    decodeAddress_encode,Quantum.ProgrammableRO.State.lookup,ProgrammableRO.empty,Option.getD_none] at h
  exact congrArg List.ofFn h

end QromOT.BatchOT.Global.CertifiedProfile
