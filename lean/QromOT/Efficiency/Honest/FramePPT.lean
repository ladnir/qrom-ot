import QromOT.Efficiency.Honest.FrameWidths

/-! Strict programs for both real flight selectors on complete state words. -/

noncomputable section
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

private theorem replyOff_ppt (h : FieldWidths F D T) :
    ComputableInPolyTime (fun k => replyOff (T k) (D k)) encUnary encUnary :=
  unary_add' (sendTape_width h) (CertifiedPartyUniform.width_option (pairs_width h))

private theorem sentOff_ppt (h : FieldWidths F D T) :
    ComputableInPolyTime (fun k => sentOff (T k) (D k)) encUnary encUnary :=
  unary_add' (replyOff_ppt h) (replyState_width h)

private theorem fromSenderOff_ppt (h : FieldWidths F D T) :
    ComputableInPolyTime (fun k => fromSenderOff (T k) (D k)) encUnary encUnary :=
  unary_add' (sentOff_ppt h) (ComputableInPolyTime.const 1)

private theorem choiceOff_ppt (h : FieldWidths F D T) :
    ComputableInPolyTime (fun k => choiceOff (T k) (D k)) encUnary encUnary :=
  unary_add' (sender_width h) (recvTape_width h)

theorem sendFrameKind_lift (h : FieldWidths F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {s : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun x => sendFrameKind (T (k x)) (D (k x)) (s x)) input encBits :=
  sendKind_lift
    (slice_lift hs ((unary_add' (fromSenderOff_ppt h) (realReply_width h)).comp hk)
      ((realReply_width h).comp hk))
    (slice_lift hs ((replyOff_ppt h).comp hk) ((replyState_width h).comp hk))
    (slice_lift hs ((sendTape_width h).comp hk) ((CertifiedPartyUniform.width_option (pairs_width h)).comp hk))
    ((ComputableInPolyTime.headD false).comp
      (slice_lift hs ((sentOff_ppt h).comp hk) (ComputableInPolyTime.const 1)))

theorem recvFrameKind_lift (h : FieldWidths F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {s : α → Word} {start : α → Bool}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime s input encBits)
    (hin : ComputableInPolyTime start input encBool) :
    ComputableInPolyTime (fun x => recvFrameKind (T (k x)) (D (k x)) (start x) (s x)) input encBits :=
  recvKind_lift
    (slice_lift hs ((unary_add' (choiceOff_ppt h)
      (CertifiedPartyUniform.width_option (choices_width h))).comp hk) ((phase_width h).comp hk))
    (slice_lift (bitsTakeWithInput hs ((sender_width h).comp hk))
      ((fromSenderOff_ppt h).comp hk) ((realReply_width h).comp hk))
    (slice_lift hs ((choiceOff_ppt h).comp hk) ((CertifiedPartyUniform.width_option (choices_width h)).comp hk))
    hin

end QromOT.BatchOT.Global.HonestQPTFrame
