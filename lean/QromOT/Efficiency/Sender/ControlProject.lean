import QromOT.Efficiency.Sender.ControlStages

/-! # Time bounds for state projections and correction delivery -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

variable (W : WidthFields F T D H tl) (hk : ComputableInPolyTime k e encUnary)
  (hs : ComputableInPolyTime s e encBits)
include W

theorem finWidth : HasWidth (fun k => simFin (F k)) :=
  width_prod (width_pi (const 1) W.outputs) (width_prod W.label (width_pi W.label W.outputs))

theorem choiceWidth : HasWidth (fun k => choice (F k)) := width_pi (const 1) W.outputs
theorem keyWidth : HasWidth (fun k => keyTape (F k) (T k)) := width_rows (width_both W.keygen) W.rows
theorem replyWidth : HasWidth (fun k => realReply (F k) (D k)) := width_option (width_message W)

include hk hs

theorem project :
    ComputableInPolyTime (fun x => nonceAt (F (k x)) (s x)) e encBits ∧
    ComputableInPolyTime (fun x => keysAt (T (k x)) (s x)) e encBits ∧
    ComputableInPolyTime (fun x => phaseAt (T (k x)) (s x)) e encBits ∧
    ComputableInPolyTime (fun x => inbox (T (k x)) (D (k x)) (s x)) e encBits ∧
    ComputableInPolyTime (fun x => outbox (T (k x)) (D (k x)) (s x)) e encBits := by
  let a := bitsDropWithInput hs ((width_nonce W).comp hk)
  let b := bitsDropWithInput a ((keyWidth W).comp hk)
  let c := bitsDropWithInput b ((width_senderStage W).comp hk)
  exact ⟨bitsTakeWithInput hs ((width_nonce W).comp hk), bitsTakeWithInput a ((keyWidth W).comp hk),
    bitsTakeWithInput b ((width_senderStage W).comp hk),bitsTakeWithInput c ((replyWidth W).comp hk),
    bitsDropWithInput c ((replyWidth W).comp hk)⟩

theorem set_lift {phase a b : X → Word}
    (hp : ComputableInPolyTime phase e encBits) (ha : ComputableInPolyTime a e encBits)
    (hb : ComputableInPolyTime b e encBits) :
    ComputableInPolyTime (fun x => set (T (k x)) (s x) (phase x) (a x) (b x)) e encBits := by
  obtain ⟨n,r,_⟩ := project W hk hs
  exact bitsAppend n (bitsAppend r (bitsAppend hp (bitsAppend ha hb)))

theorem done_lift :
    ComputableInPolyTime (fun x => done (T (k x)) (D (k x)) (s x)) e encBits := by
  obtain ⟨_,_,_,a,b⟩ := project W hk hs
  exact bitsAppend ((bitsReplicate false).comp ((replyWidth W).comp hk))
    (set_lift W hk hs (tag_ppt (const [true,true]) (const []) ((width_senderStage W).comp hk)) a b)

theorem save_lift {a : X → Word} (ha : ComputableInPolyTime a e encBits) :
    ComputableInPolyTime (fun x => save (T (k x)) (D (k x)) (s x) (a x)) e encBits := by
  obtain ⟨_,_,p,_,b⟩ := project W hk hs
  exact set_lift W hk hs p ha b

theorem finish_lift {r : X → Word} (hr : ComputableInPolyTime r e encBits) :
    ComputableInPolyTime (fun x => finish (T (k x)) (D (k x)) (s x) (r x)) e encBits := by
  obtain ⟨_,_,_,a,_⟩ := project W hk hs
  let y := bitsDropWithInput hr (const 1)
  let seed := bitsTakeWithInput y (W.outSeed.comp hk)
  let fin := bitsTakeWithInput (bitsDropWithInput y (W.outSeed.comp hk)) ((finWidth W).comp hk)
  let u := bitsTakeWithInput fin ((choiceWidth W).comp hk)
  let msg := tag_ppt (const [true]) (tag_ppt (const [false,true]) (bitsAppend seed u)
    ((width_message W).comp hk)) ((replyWidth W).comp hk)
  exact bitsAppend msg (set_lift W hk hs (tag_ppt (const [false,true]) fin ((width_senderStage W).comp hk)) a msg)

end QromOT.BatchOT.Global.CertifiedSenderControl
