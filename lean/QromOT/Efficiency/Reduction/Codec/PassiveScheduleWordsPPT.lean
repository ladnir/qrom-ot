import QromOT.Efficiency.Reduction.Codec.PassiveScheduleKernel

/-! Uniform word operations for fixed-width cached scheduling. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform HonestQPTFrame
open HonestQPTState (TapeFields)
open HonestQPTField (branch_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem flight5Width (w : FieldWidths F D T) : HasWidth (fun k => flight5 (F k) (D k)) :=
  width_prod w.outSeed (choices_width w)

theorem flight6Width (w : FieldWidths F D T) : HasWidth (fun k => flight6 (F k) (D k)) :=
  width_prod w.outSalt (pairs_width w)

theorem frontPrefixWidth (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => frontPrefixOff (F k)) encUnary encUnary := by
  unfold frontPrefixOff
  have hd : HasWidth (fun k => SimQPT.digestCode (F k)) := w.digest
  have hp : HasWidth (fun k => prefixPatch (F k)) :=
    width_option (width_prod (width_prod hd hd) w.seed)
  exact unary_add' (ComputableInPolyTime.const 1) hp

theorem frontStageWidth (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => stageOff (D k)) encUnary encUnary := by
  have hd : HasWidth (fun k => SimQPT.digestCode (F k)) := w.digest
  have hpr : HasWidth (fun k => prefixRecord (F k) (D k)) :=
    width_prod (flight1_width w) (width_prod hd (width_prod w.seed (flight4_width w)))
  exact unary_add' (frontPrefixWidth w) (width_option hpr)

theorem frontSenderWidth (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => frontSenderOff (D k)) encUnary encUnary :=
  unary_add' (frontStageWidth w) (ComputableInPolyTime.const 2)

theorem frontReceiverWidth (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => frontReceiverOff (D k)) encUnary encUnary :=
  unary_add' (frontSenderWidth w) (realReply_width w)

variable {X : Type} {enc : X ↪ Word} {k : X → ℕ} {f r g ready warm : X → Word} {i : X → Bool}

theorem readSender_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => senderAt (D (k x)) (f x)) enc encBits :=
  slice_lift hf ((frontSenderWidth w).comp hk) ((realReply_width w).comp hk)

theorem readReceiver_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => receiverAt (D (k x)) (f x)) enc encBits :=
  slice_lift hf ((frontReceiverWidth w).comp hk) ((realReply_width w).comp hk)

theorem updateFront_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encBool) (hf : ComputableInPolyTime f enc encBits)
    (hg : ComputableInPolyTime g enc encBits) (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun x => updateFront (D (k x)) (f x) (g x) (i x) (r x)) enc encBits :=
  bitsAppend (bitsAppend (bitsAppend (bitsTakeWithInput hf ((frontStageWidth w).comp hk)) hg)
    (ComputableInPolyTime.ite hi hr (readSender_lift w hk hf)))
    (ComputableInPolyTime.ite hi (readReceiver_lift w hk hf) hr)

theorem decodeWarm_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => decodeWarm (D (k x)) (f x)) enc encBits := by
  let test j := decide_eq' (bitsTakeWithInput hf (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.const (true :: tagWord (j : Fin 6)))
  let msg t (hw : ℕ → ℕ) (h : ComputableInPolyTime hw encUnary encUnary) :=
    encodeMessage_ppt w hk (ComputableInPolyTime.const t)
      (slice_lift hf (ComputableInPolyTime.const 4) (h.comp hk))
  exact ComputableInPolyTime.ite (test 0) (msg [false,false] _ (flight1_width w))
    (ComputableInPolyTime.ite (test 3) (msg [true,false] _ (flight4_width w))
      (ComputableInPolyTime.ite (test 4) (msg [false,true] _ (flight5Width w))
        (ComputableInPolyTime.ite (test 5) (msg [true,true] _ (flight6Width w))
          ((bitsReplicate false).comp ((realReply_width w).comp hk)))))

variable {hide : ∀ j, RowHiding (F j)} {tail : ∀ j, BitCode (hide j).Tail}
  {matrix : ∀ j, BitCode (F j).RowPub}

theorem honestInnerWidth (w : FieldWidths F D T) (v : FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix) :
    HasWidth (fun k => honestInner (F k) (T k) (D k) (tail k) (matrix k)) := by
  have h := (uniform_honestPrefix w v ht hm).width
  have h' := (uniform_passiveFront w v).width
  refine (unary_sub' h h').of_enc_eq ?_
  intro j
  rw [honestPrefix_width]
  exact congrArg encUnary (Nat.add_sub_cancel _ _).symm

set_option maxHeartbeats 1400000 in
theorem warmWord_lift (w : FieldWidths F D T) (v : FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime ready enc encBits) (hs : ComputableInPolyTime warm enc encBits) :
    ComputableInPolyTime (fun x => warmWord (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))
      (ready x) (warm x)) enc encBits := by
  let a := ((uniform_honestCoins w v ht).width).comp hk
  let ww := ((uniform_honestWrites w v hm).width).comp hk
  let h := ((((uniform_honestWrites w v hm).prod (uniform_honestWarm w v)).width).comp hk)
  let pad := (bitsReplicate false).comp (unary_sub' (unary_max.comp (a.prod h)) h)
  have hw := bitsAppend (bitsAppend (ComputableInPolyTime.const [true]) (bitsAppend (bitsTakeWithInput hr ww) hs)) pad
  refine hw.of_enc_eq ?_
  intro x
  unfold warmWord
  rfl

theorem warmFinish_lift (w : FieldWidths F D T) (v : FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix)
    {result : X → Word × Word} (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encBool) (hf : ComputableInPolyTime f enc encBits)
    (hr : ComputableInPolyTime ready enc encBits)
    (hs : ComputableInPolyTime result enc (encProd encBits encBits)) :
    ComputableInPolyTime (fun x => warmFinish (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))
      (i x) (f x) (ready x) (result x)) enc (encProd encBits encBits) := by
  let msg := decodeWarm_lift w hk ((ComputableInPolyTime.fst encBits encBits).comp hs)
  let inner := warmWord_lift w v ht hm hk hr ((ComputableInPolyTime.snd encBits encBits).comp hs)
  let cache := updateFront_lift w hk hi hf (ComputableInPolyTime.const [false,true]) msg
  exact msg.prod (bitsAppend inner (ComputableInPolyTime.ite (branch_lift msg) cache hf))

end QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule
