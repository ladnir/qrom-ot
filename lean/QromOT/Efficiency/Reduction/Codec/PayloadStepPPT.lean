import QromOT.Efficiency.Reduction.Codec.PayloadStep

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins rows)
open HonestQPTField
open HonestQPTFrame (FieldWidths recvTape_width phase_width choices_width message_width slice_lift)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

theorem senderPayloadStep_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T) (wa : LocalWidths F)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    {x : Y → X} {k : Y → ℕ} {st : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime st i encBits) :
    ComputableInPolyTime (fun y => senderPayloadStep sid eval (x y) A B (k y) (st y))
      i (encProd encBits encBits) := by
  let rw := (width_option (message_width w)).comp hk
  let tw := (recvTape_width w).comp hk
  let tape := slice_lift hs (wc.comp hk) tw
  let seed := bitsDropWithInput tape (unary_sub' tw (w.outSeed.comp hk))
  let co := unary_add' (unary_add' (wc.comp hk) tw) ((HonestQPTFrame.flight1_width w).comp hk)
  let cho := bitsDropWithInput (slice_lift hs co ((width_option (choices_width w)).comp hk)) (const 1)
  let phase := slice_lift hs ((senderPhaseOffset_ppt w wc).comp hk) ((phase_width w).comp hk)
  let lab := slice_lift phase (const 2) ((SimQPT.width_rows w.label w.rows).comp hk)
  let inbox := slice_lift hs ((senderInOffset_ppt w wc).comp hk) rw
  let salt := slice_lift inbox (const 3) (w.outSalt.comp hk)
  let cipher := slice_lift inbox (unary_add' (const 3) (w.outSalt.comp hk))
    ((width_pi (width_pi w.message (const 2)) w.n).comp hk)
  exact senderPayloadResult_lift w wc hk hs (fixedPayload_lift sid he A B w wa aw nw
    hx hk seed cho lab salt cipher)

end QromOT.BatchOT.Global.CertifiedFixedCodec
