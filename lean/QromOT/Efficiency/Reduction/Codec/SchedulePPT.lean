import QromOT.Efficiency.Reduction.Codec.ScheduleDispatch

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderScheduleWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ}
    {st req : X → Word} {tick : X → Bool → Word → Word × Word}
    (w : FieldWidths F D T) (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (hr : ComputableInPolyTime req i encBits)
    (ht : ComputableInPolyTime (fun p : X × Bool × Word => tick p.1 p.2.1 p.2.2)
      (encProd i (encProd encBool encBits)) (encProd encBits encBits)) :
    ComputableInPolyTime (fun x => senderScheduleWord (T (k x)) (D (k x)) (tick x) (st x) (req x))
      i (encProd encBits encBits) := by
  let who := slice_lift hr (const 2) (const 1)
  let tag := bitsTakeWithInput hr (const 2)
  let rd := decide_eq' tag (const [false,true])
  let sd := decide_eq' who (const [false])
  let rdState := senderReadResult_lift w wc hk hs sd
  let deliver := (decide_eq' tag (const [false,false])).bool_and' (decide_eq' who (const [true]))
  let inject := (decide_eq' tag (const [true,false])).bool_and' sd
  let mw := (message_width w).comp hk
  let rw := (width_option (message_width w)).comp hk
  let msg := bitsCons (const true) (slice_lift hr (const 3) mw)
  let patched := put_lift hs msg ((senderInOffset_ppt w wc).comp hk) rw
  let noop := ((bitsReplicate false).comp rw).prod hs
  let one := ht.comp (id'.prod ((const true).prod hs))
  let other := ht.comp (id'.prod ((const false).prod patched))
  refine (rd.ite rdState (deliver.ite one (inject.ite other noop))).of_enc_eq fun x => ?_
  simp only [senderScheduleWord,Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true]
  congr 1

end QromOT.BatchOT.Global.CertifiedFixedCodec
