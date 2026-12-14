import QromOT.Efficiency.Reduction.Codec.TickExact

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderTickWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {st : X → Word}
    {start : X → Bool} {first : X → Word → Word} {response payload : X → Word → Word × Word}
    (w : FieldWidths F D T) (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (hb : ComputableInPolyTime start i encBool)
    (hf : ComputableInPolyTime (Function.uncurry first) (encProd i encBits) encBits)
    (hr : ComputableInPolyTime (Function.uncurry response) (encProd i encBits) (encProd encBits encBits))
    (hp : ComputableInPolyTime (Function.uncurry payload) (encProd i encBits) (encProd encBits encBits)) :
    ComputableInPolyTime (fun x => senderTickWord (T (k x)) (D (k x)) (st x) (start x)
      (first x) (response x) (payload x)) i (encProd encBits encBits) := by
  let keyoff := unary_add' (wc.comp hk) ((recvTape_width w).comp hk)
  let keys := slice_lift hs keyoff ((flight1_width w).comp hk)
  let phase := slice_lift hs ((senderPhaseOffset_ppt w wc).comp hk) (const 2)
  let inbox := slice_lift hs ((senderInOffset_ppt w wc).comp hk) (const 3)
  let cho := slice_lift hs (unary_add' keyoff ((flight1_width w).comp hk)) (const 1)
  let haveChoice := decide_eq' cho (const [true])
  let init := hb.bool_and' (decide_eq' phase (const [false,false]))
  let confirmation := (decide_eq' phase (const [true,false])).bool_and'
    ((decide_eq' inbox (const [true,true,false])).bool_and' haveChoice)
  let finish := (decide_eq' phase (const [false,true])).bool_and'
    ((decide_eq' inbox (const [true,true,true])).bool_and' haveChoice)
  let firstResult := senderFirstResult_lift w wc hk hs keys (hf.comp (id'.prod keys))
  let pair := id'.prod hs
  let idle := ((bitsReplicate false).comp ((width_option (message_width w)).comp hk)).prod hs
  refine (init.ite firstResult (confirmation.ite (hr.comp pair) (finish.ite (hp.comp pair) idle))).of_enc_eq fun x => ?_
  simp only [senderTickWord,Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true]
  congr 1

end QromOT.BatchOT.Global.CertifiedFixedCodec
