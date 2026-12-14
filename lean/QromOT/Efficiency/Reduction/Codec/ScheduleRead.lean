import QromOT.Efficiency.Reduction.Codec.ScheduleResult

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields receiverPhase recvCoins)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def senderReadResult (T : TapeFields P) (D : Fields P) (st : Word) (readSender : Bool) :
    Word × Word :=
  (slice st (if readSender then senderInOffset T D else senderOutOffset T D) (realReply P D).width,st)

theorem senderReadResult_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (readSender : Bool) :
    senderReadResult T D (word (senderPrefix P T D) (d,m)) readSender =
      (word (realReply P D) (if readSender then m.fromSender else m.fromReceiver),
        word (senderPrefix P T D) (d,m)) := by
  cases readSender
  · let pre := word (senderCoins P T D) d ++ word (recvCoins P T D) m.coins ++
      word (flight1Code P) m.keys ++ word (option (choice P)) m.choice ++ word (receiverPhase P D) m.phase
    have hp : pre.length = senderOutOffset T D := by
      simp only [pre,senderOutOffset,senderPhaseOffset,senderChoiceOffset,List.length_append,word_length]
    simp only [senderReadResult,Bool.false_eq_true,ite_false,Prod.mk.injEq,and_true]
    rw [word_senderPrefix,← hp]
    simpa only [pre,word_length,List.append_assoc] using
      slice_append pre (word (realReply P D) m.fromReceiver) (word (realReply P D) m.fromSender)
  · let pre := word (senderCoins P T D) d ++ word (recvCoins P T D) m.coins ++
      word (flight1Code P) m.keys ++ word (option (choice P)) m.choice ++
      word (receiverPhase P D) m.phase ++ word (realReply P D) m.fromReceiver
    have hp : pre.length = senderInOffset T D := by
      simp only [pre,senderInOffset,senderOutOffset,senderPhaseOffset,senderChoiceOffset,
        List.length_append,word_length]
    simp only [senderReadResult,ite_true,Prod.mk.injEq,and_true]
    rw [word_senderPrefix,← hp]
    simpa only [pre,word_length,List.append_nil] using slice_append pre (word (realReply P D) m.fromSender) []

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderReadResult_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {st : X → Word}
    {b : X → Bool} (w : FieldWidths F D T) (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (hb : ComputableInPolyTime b i encBool) :
    ComputableInPolyTime (fun x => senderReadResult (T (k x)) (D (k x)) (st x) (b x))
      i (encProd encBits encBits) :=
  (slice_lift hs (hb.ite ((senderInOffset_ppt w wc).comp hk) ((senderOutOffset_ppt w wc).comp hk))
    ((width_option (message_width w)).comp hk)).prod hs

end QromOT.BatchOT.Global.CertifiedFixedCodec
