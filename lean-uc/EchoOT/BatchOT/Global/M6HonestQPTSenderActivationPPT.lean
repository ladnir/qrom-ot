import EchoOT.BatchOT.Global.M6HonestQPTSenderActivation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTReadWord
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFrame hiding Word
open M6HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem replyOff_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => replyOff (T k) (D k)) encUnary encUnary :=
  unary_add' (sendTape_width w) (M6PartyUniform.width_option (pairs_width w))

theorem sentOff_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => sentOff (T k) (D k)) encUnary encUnary :=
  unary_add' (replyOff_width w) (replyState_width w)

theorem fromSenderOff_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => fromSenderOff (T k) (D k)) encUnary encUnary :=
  unary_add' (sentOff_width w) (ComputableInPolyTime.const 1)

theorem fromReceiverOff_width (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => fromReceiverOff (T k) (D k)) encUnary encUnary :=
  unary_add' (fromSenderOff_width w) (realReply_width w)

theorem activation_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (hf : ComputableInPolyTime (fun k => word (F k).seedCode (sf k)) encUnary encBits)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {s : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => activation sid R A B O I sf (k a) (s a)) := by
  let htape := bitsTakeWithInput hs ((sendTape_width w).comp hk)
  let hOff := unary_add' ((fromReceiverOff_width w).comp hk) (ComputableInPolyTime.const 3)
  have hresponse := response_lift sid R A B O I sf w v wa hf hk htape
    (slice_lift hs hOff ((flight1_width w).comp hk))
  let p := ComputableInPolyTime.fst input encBits
  let out := ComputableInPolyTime.snd input encBits
  let hreply := (realReply_width w).comp (hk.comp p)
  let houtOff := (fromSenderOff_width w).comp (hk.comp p)
  have hmsg := encodeMessage_ppt w (hk.comp p) (ComputableInPolyTime.const [true,false])
    (bitsTakeWithInput out ((flight4_width w).comp (hk.comp p)))
  have hsave := tag_ppt (ComputableInPolyTime.const [true]) out ((replyState_width w).comp (hk.comp p))
  have hrState := put_lift (hs.comp p) hsave ((replyOff_width w).comp (hk.comp p)) ((replyState_width w).comp (hk.comp p))
  have hr := hresponse.map_with (f := fun a w => responseResult (T (k a)) (D (k a)) (s a) w)
    (hmsg.prod (put_lift hrState hmsg houtOff hreply))
  have hpayload := M6HonestQPTPayload.sendFlight_lift sid R A B w wa hk
    (slice_lift hs hOff (w.outSeed.comp hk))
    (slice_lift hs (unary_add' hOff (w.outSeed.comp hk)) ((choices_width w).comp hk))
    (tapeLabels_lift w hk htape)
    (slice_lift hs (unary_add' (unary_add' ((replyOff_width w).comp hk) (ComputableInPolyTime.const 1))
      ((flight4_width w).comp hk)) (w.label.comp hk))
    (tapeOutSalt_lift w hk htape)
    (slice_lift hs (unary_add' ((sendTape_width w).comp hk) (ComputableInPolyTime.const 1)) ((pairs_width w).comp hk))
  have hpl := encodeMessage_ppt w (hk.comp p) (ComputableInPolyTime.const [true,true]) out
  have hpState := put_lift (hs.comp p) (ComputableInPolyTime.const [true]) ((sentOff_width w).comp (hk.comp p))
    (ComputableInPolyTime.const 1)
  have hp := hpayload.map_with (f := fun a w => payloadResult (T (k a)) (D (k a)) (s a) w)
    (hpl.prod (put_lift hpState hpl houtOff hreply))
  let cls := sendFrameKind_lift w hk hs
  have htest (t : Word) := decide_eq' cls (ComputableInPolyTime.const t)
  have hz := (((bitsReplicate false).comp ((realReply_width w).comp hk)).prod hs).isOraclePPTOn (Operation := DeviceOperation ⊕ Bool)
  exact IsOraclePPTOn.ite (htest [true,false]) hr (IsOraclePPTOn.ite (htest [false,true]) hp hz)

end EchoOT.BatchOT.Global.M6HonestQPTSender
