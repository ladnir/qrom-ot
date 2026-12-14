import EchoOT.BatchOT.Global.M6FixedCodecTickSlots
import EchoOT.BatchOT.Global.M6FixedCodecPayload
import EchoOT.BatchOT.Global.M6HonestQPTPayloadActivation

namespace EchoOT.BatchOT.Global.M6FixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout M6NetworkCodecs M6NetworkPorts M6PartyUniform
open M6HonestQPTState (TapeFields recvCoins receiverPhase rows)
open M6HonestQPTFrame
open M6HonestQPTPayload (deliverWord deliverWord_exact)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def senderPayloadResult (T : TapeFields P) (D : Fields P) (st out : Word) : Word × Word :=
  (List.replicate (realReply P D).width false,
    put st (senderPhaseOffset T D) (receiverPhase P D).width (deliverWord P D out))

theorem senderPayloadResult_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (out : P.Output) :
    senderPayloadResult T D (word (senderPrefix P T D) (d,m)) (word (output P D) out) =
      (word (realReply P D) none,word (senderPrefix P T D) (d,{m with phase := .done (.delivered out)})) := by
  simp only [senderPayloadResult,deliverWord_exact,senderPutPhase_exact,realReply,word_option_none]

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

theorem senderPayloadResult_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {st out : X → Word}
    (w : FieldWidths F D T) (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (ho : ComputableInPolyTime out i encBits) :
    ComputableInPolyTime (fun x => senderPayloadResult (T (k x)) (D (k x)) (st x) (out x))
      i (encProd encBits encBits) := by
  let rr := ((width_option (message_width w)).comp hk)
  let pp := ((phase_width w).comp hk)
  let op := ((width_option (width_pi w.message w.n)).comp hk)
  exact ((bitsReplicate false).comp rr).prod
    (put_lift hs (tag_ppt (const [true,true]) (tag_ppt (const [true]) ho op) pp)
      ((senderPhaseOffset_ppt w wc).comp hk) pp)

end EchoOT.BatchOT.Global.M6FixedCodec
