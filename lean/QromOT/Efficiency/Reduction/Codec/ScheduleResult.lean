import QromOT.Efficiency.Reduction.Codec.ScheduleSlots
import QromOT.Efficiency.Reduction.Codec.TableRead

/-! Exact mailbox and phase updates used by the fixed-bank schedule. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields rows receiverPhase recvCoins)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def senderFirstResult (T : TapeFields P) (D : Fields P) (s keys digest : Word) : Word × Word :=
  let msg := encodeMessage P D [false,false] keys
  let state := put s (senderOutOffset T D) (realReply P D).width msg
  let phase := tag [true,false] digest (receiverPhase P D).width
  (msg,put state (senderPhaseOffset T D) (receiverPhase P D).width phase)

theorem senderFirstResult_exact (T : TapeFields P) (D : Fields P)
    (c : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (d : BitVec P.wb) :
    senderFirstResult T D (word (senderPrefix P T D) (c,m)) (word (flight1Code P) m.keys)
      (HonestQPTField.VecWord P.wb d) =
    (word (realReply P D) (some (.keys m.keys)),word (senderPrefix P T D)
      (c,{m with phase := .checking d, fromReceiver := some (.keys m.keys)})) := by
  simp only [senderFirstResult,encodeMessage_keys,checking_word,senderPutOut_exact,senderPutPhase_exact]

def senderDoneResult (T : TapeFields P) (D : Fields P) (s outputValue : Word) : Word × Word :=
  (List.replicate (realReply P D).width false,
    put s (senderPhaseOffset T D) (receiverPhase P D).width
      (tag [true,true] outputValue (receiverPhase P D).width))

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderPhaseOffset_ppt (w : FieldWidths F D T)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k))) :
    ComputableInPolyTime (fun k => senderPhaseOffset (T k) (D k)) encUnary encUnary :=
  unary_add' (unary_add' (unary_add' wc (recvTape_width w)) (flight1_width w))
    (width_option (choices_width w))

theorem senderOutOffset_ppt (w : FieldWidths F D T)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k))) :
    ComputableInPolyTime (fun k => senderOutOffset (T k) (D k)) encUnary encUnary :=
  unary_add' (senderPhaseOffset_ppt w wc) (phase_width w)

theorem senderInOffset_ppt (w : FieldWidths F D T)
    (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k))) :
    ComputableInPolyTime (fun k => senderInOffset (T k) (D k)) encUnary encUnary :=
  unary_add' (senderOutOffset_ppt w wc) (width_option (message_width w))

end QromOT.BatchOT.Global.CertifiedFixedCodec
