import EchoOT.BatchOT.Global.M6FixedCodecResponseResult

namespace EchoOT.BatchOT.Global.M6FixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6NetworkPorts M6PartyUniform
open M6HonestQPTState (TapeFields)
open M6HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderResponseResult_lift {X : Type} {i : X ↪ Word} {k : X → ℕ}
    {st lab α correction : X → Word} {ok : X → Bool} (w : FieldWidths F D T)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (hl : ComputableInPolyTime lab i encBits) (ha : ComputableInPolyTime α i encBits)
    (hc : ComputableInPolyTime correction i encBits) (ho : ComputableInPolyTime ok i encBool) :
    ComputableInPolyTime (fun x => senderResponseResult (T (k x)) (D (k x)) (st x)
      (lab x) (α x) (correction x) (ok x)) i (encProd encBits encBits) := by
  let rw := (width_option (message_width w)).comp hk
  let ph := (phase_width w).comp hk
  let msg := encodeMessage_ppt w hk (const [false,true]) (bitsAppend ha hc)
  let patched := put_lift hs msg ((senderOutOffset_ppt w wc).comp hk) rw
  let off := (senderPhaseOffset_ppt w wc).comp hk
  let yes := msg.prod (put_lift patched (tag_ppt (const [false,true]) hl ph) off ph)
  let z := ((bitsReplicate false).comp ((width_option (width_pi w.message w.n)).comp hk))
  let no := ((bitsReplicate false).comp rw).prod (put_lift hs (tag_ppt (const [true,true]) z ph) off ph)
  exact ho.ite yes no

end EchoOT.BatchOT.Global.M6FixedCodec
