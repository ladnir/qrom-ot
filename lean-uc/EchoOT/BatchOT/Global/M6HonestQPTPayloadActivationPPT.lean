import EchoOT.BatchOT.Global.M6HonestQPTPayloadActivation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTPayload

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTFrame hiding Word
open M6HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem receiverActivation_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {s : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime s input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => receiverActivation sid R A B (k a) (s a)) := by
  let hsr := (sender_width w).comp hk
  let hrv := (recvTape_width w).comp hk
  let hos := w.outSeed.comp hk
  let hc := (choices_width w).comp hk
  let hco := unary_add' hsr hrv
  let hch := unary_add' hco ((M6PartyUniform.width_option (choices_width w)).comp hk)
  let hso := unary_add' (unary_add' (unary_add' ((sendTape_width w).comp hk)
    ((M6PartyUniform.width_option (pairs_width w)).comp hk)) ((replyState_width w).comp hk))
    (ComputableInPolyTime.const 1)
  let hdata := unary_add' hso (ComputableInPolyTime.const 3)
  let hζ := w.outSalt.comp hk
  have hrun := receive_lift sid R A B w wa hk
    (slice_lift hs (unary_add' hsr (unary_sub' hrv hos)) hos)
    (slice_lift hs (unary_add' hco (ComputableInPolyTime.const 1)) hc)
    (slice_lift hs (unary_add' hch (ComputableInPolyTime.const 2)) ((M6PartyUniform.width_pi w.label w.rows).comp hk))
    (slice_lift hs hdata hζ) (slice_lift hs (unary_add' hdata hζ) ((pairs_width w).comp hk))
  let p := ComputableInPolyTime.fst input encBits
  let r := ComputableInPolyTime.snd input encBits
  have hres := tag_ppt (ComputableInPolyTime.const [true,true])
    (tag_ppt (ComputableInPolyTime.const [true]) r
      ((M6PartyUniform.width_option (M6PartyUniform.width_pi w.message w.n)).comp (hk.comp p)))
    ((phase_width w).comp (hk.comp p))
  exact hrun.map_with ((bitsReplicate false |>.comp ((realReply_width w).comp (hk.comp p))).prod
    (put_lift (hs.comp p) hres (hch.comp p) ((phase_width w).comp (hk.comp p))))

end EchoOT.BatchOT.Global.M6HonestQPTPayload
