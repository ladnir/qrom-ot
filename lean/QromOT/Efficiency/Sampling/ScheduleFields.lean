import QromOT.Efficiency.Sampling.AfterDraw

/-! # Assembling the passive reduction's classical network requests -/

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

open CertifiedFixedCodec HonestQPTFrame CertifiedRows
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]

open HonestQPTField (Algebra Crypto)
open HonestQPTTags (CheckIndex)
open HonestQPTFirst (LocalWidths)
open HonestQPTSender (OddWord)
open HonestQPTReadWord (ReadFields)
open CertifiedPrivate

variable {hide : ∀ j, Receiver.Rows.RowHiding (F j)}
    {tail : ∀ j, BitCode (hide j).Tail}

variable [∀ j, Nonempty (F j).Table]
  (deflt : ∀ k, HonestPublicState (I.hide k)) {tl : ∀ j, BitCode (I.hide j).Tail}

open CertifiedFixedCodec.PassiveSchedule
open CertifiedNetworkCodecs (schedule realReply)
theorem schedule_fields (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (htl : UniformCode tl) (hm : UniformCode matrix)
    (a : ChallengeCode matrix port)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (cold : DefaultWord (fun j => honestCoins (F j) (T j) (D j) (tl j)))
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits)
    (hreq : ComputableInPolyTime msg enc encBits)
    (hd : ComputableInPolyTime (fun j => word
      (honestPrefix (F j) (T j) (D j) (tl j) (matrix j)) (deflt j)) encUnary encBits)
    (msgFull : ∀ j, Function.Surjective (D j).message.enc) :
    IsPPTOn enc (encProd encBits encBits) (fun x =>
      let c := fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j)
      passiveScheduleDraw I D sid c deflt port sidCode coords (k x) (st x) (msg x)) := by
  let c := fun j => honestPrefix (F j) (T j) (D j) (tl j) (matrix j)
  let Y := fun x => PassiveReads.Small (F (k x)) × Compact.PassiveReduction.State (I.hide (k x))
  let code := fun x => postDrawCode I c (k x)
  have hp := passiveDraw_fields I D sid deflt u w t v htl hm a R A B O idx wa nw cold hk hs hd msgFull
  refine passiveScheduleDraw_ppt I D sid c deflt port sidCode coords k st msg hp ?_
  have i := sigmaFst enc code
  exact afterDraw_fields (k := fun y : Σ x, Y x => k y.1)
    (st := fun y => st y.1) (msg := fun y => msg y.1) I D sid u w t v htl hm a R A B O idx wa nw cold
    (hk.comp i) (hs.comp i) (hreq.comp i) msgFull (fun y => y.2) (postDrawWord I c k enc)

end QromOT.BatchOT.Global.CertifiedProfile
