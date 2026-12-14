import QromOT.Efficiency.Sampling.PassiveDraw

/-! # Computing the coherent gate descriptor after a private draw -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table]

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

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {st msg : X → List Bool}

open CertifiedRows CertifiedFixedCodec HonestQPTFrame
variable {matrix : ∀ j, BitCode (F j).RowPub}
    {tail : ∀ j, BitCode (I.hide j).Tail}
    {T : ∀ j, HonestQPTState.TapeFields (F j)}

omit [∀ k, Nonempty (F k).Table] in
theorem postDrawWord (k : X → ℕ) (enc : X ↪ List Bool) :
    ComputableInPolyTime (fun y : Σ x,
      PassiveReads.Small (F (k x)) × Compact.PassiveReduction.State (I.hide (k x)) =>
        word (c (k y.1)) (y.2.2,some y.2.1))
      (encSigma enc (fun x => postDrawCode I c (k x))) encBits :=
  readDraw enc (fun x => postDrawCode I c (k x))

variable [∀ j, Nonempty (F j).Row]

theorem passiveReady_ppt (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (hm : UniformCode matrix)
    (htail : UniformCode tail)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (h : IsPPTOn enc encBits (fun x =>
      let c := fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)
      postDrawCode I c (k x) <$> passiveDraw I sid c d port sidCode coords (k x) (st x))) :
    IsPPTOn enc prepEnc (fun x => passiveReady I sid
      (fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)) d port sidCode coords
      (k x) (st x)) := by
  let c := fun j => honestPrefix (F j) (T j) (D j) (tail j) (matrix j)
  let Y := fun x => PassiveReads.Small (F (k x)) × Compact.PassiveReduction.State (I.hide (k x))
  let code := fun x => postDrawCode I c (k x)
  let tab := fun x => passiveTables sid sidCode coords (k x) (st x) sid
  let f := fun y : Σ x, Y x => (readyValue (I.hide (k y.1)) (tab y.1).main
    (tab y.1).bind (parseHeader port (k y.1) (st y.1)).2 y.2.2).1
  let z := fun y : Σ x, Y x => honestInput (S := fun _ => Sid) (b := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) (k y.1) (bankInput (st y.1)) (f y)
    y.2.1 (history (F (k y.1)) Sid (st y.1))
  have i := sigmaFst enc code
  have hword := readDraw enc code
  have desc : ComputableInPolyTime z (encSigma enc code) (doubleEncoding encUnary) :=
    privateDescriptor_ppt (k := fun y : Σ x, Y x => k y.1) (st := fun y => st y.1) I D sid u w t v a hm htail (hk.comp i) (hs.comp i)
      (fun y => tab y.1) (fun y => y.2) (postDrawWord I c k enc)
  have result := mapDraw (code := code) (out := prepEnc)
    (draw := fun x => passiveDraw I sid c d port sidCode coords (k x) (st x))
    (fun y => (code y.1 y.2,z y)) h (hword.prod desc)
  unfold passiveReady
  exact result

end QromOT.BatchOT.Global.CertifiedProfile
