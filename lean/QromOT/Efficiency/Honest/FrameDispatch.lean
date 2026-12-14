import QromOT.Efficiency.Honest.RecvKind

/-! Connect the packed flight classifiers to the native state encodings. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTDispatch

variable {P : Params}

private theorem slice_slot {X : Type} (pre : Word) (c : BitCode X) (x : X) (post : Word) :
    slice (pre ++ word c x ++ post) pre.length c.width = word c x := by
  rw [← CertifiedPartyUniform.length_word c x]
  exact slice_append pre _ post

private theorem pairs_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    slice (sendWord T D s) (pairsOff T) (option (pairs P D)).width =
      word (option (pairs P D)) s.pairs := by
  simpa only [sendWord,pairsOff,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using
    slice_slot (word (sendCoins P T) s.coins) (option (pairs P D)) s.pairs
      (word (replyStateCode D) s.sender ++ [s.sentPayload] ++
        word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver)

private theorem reply_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    slice (sendWord T D s) (replyOff T D) (replyStateCode D).width =
      word (replyStateCode D) s.sender := by
  simpa only [sendWord,replyOff,pairsOff,List.length_append,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using
    slice_slot (word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs)
      (replyStateCode D) s.sender
      ([s.sentPayload] ++ word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver)

private theorem sent_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    (slice (sendWord T D s) (sentOff T D) 1).headD false = s.sentPayload := by
  have h := slice_append
    (word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++ word (replyStateCode D) s.sender)
    [s.sentPayload] (word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver)
  have he := congrArg (fun w : Word => w.headD false) h
  simpa only [sendWord,sentOff,replyOff,pairsOff,List.length_append,CertifiedPartyUniform.length_word,
    List.length_cons,List.length_nil,Nat.zero_add,List.append_assoc,Nat.add_assoc,List.headD_cons] using he

private theorem fromSender_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    slice (sendWord T D s) (fromSenderOff T D) (realReply P D).width =
      word (realReply P D) s.fromSender := by
  simpa only [sendWord,fromSenderOff,sentOff,replyOff,pairsOff,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using
    slice_slot (word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
      word (replyStateCode D) s.sender ++ [s.sentPayload]) (realReply P D) s.fromSender
      (word (realReply P D) s.fromReceiver)

def sendFrameKind (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  sendKind (slice s (fromReceiverOff T D) (realReply P D).width)
    (slice s (replyOff T D) (replyStateCode D).width) ((slice s (sentOff T D) 1).headD false)
    (slice s (pairsOff T) (option (pairs P D)).width)

theorem sendFrameKind_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    sendFrameKind T D (word (sender P T D) s) = sendTag (sendFlight s) := by
  rw [sendWord_exact,sendFrameKind,fromReceiver_exact,reply_exact,sent_exact,pairs_exact,sendKind_exact]

private theorem choice_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    slice (localWord T D s) (choiceOff T D) (option (choice P)).width =
      word (option (choice P)) s.choice := by
  simpa only [localWord,choiceOff,recvTapeOff,List.length_append,← sendWord_exact _ _ s.sender,
    CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using
    slice_slot (sendWord T D s.sender ++ word (recvCoins P T D) s.r)
      (option (choice P)) s.choice (word (receiverPhase P D) s.receiver)

private theorem phase_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    slice (localWord T D s) (phaseOff T D) (receiverPhase P D).width =
      word (receiverPhase P D) s.receiver := by
  simpa only [localWord,phaseOff,choiceOff,recvTapeOff,List.length_append,List.append_nil,
    ← sendWord_exact _ _ s.sender,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using
    slice_slot (sendWord T D s.sender ++ word (recvCoins P T D) s.r ++ word (option (choice P)) s.choice)
      (receiverPhase P D) s.receiver []

private theorem sender_prefix (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    (localWord T D s).take (recvTapeOff T D) = sendWord T D s.sender := by
  rw [recvTapeOff, ← CertifiedPartyUniform.length_word (sender P T D) s.sender, sendWord_exact]
  simp [localWord,List.append_assoc]

def recvFrameKind (T : TapeFields P) (D : Fields P) (start : Bool) (s : Word) : Word :=
  recvKind start (slice s (phaseOff T D) (receiverPhase P D).width)
    (slice (s.take (recvTapeOff T D)) (fromSenderOff T D) (realReply P D).width)
    (slice s (choiceOff T D) (option (choice P)).width)

theorem recvFrameKind_exact (T : TapeFields P) (D : Fields P) (start : Bool) (s : OTReal.Local P) :
    recvFrameKind T D start (word (localState P T D) s) = recvTag (recvFlight start s) := by
  rw [localWord_exact,recvFrameKind,phase_exact,sender_prefix,fromSender_exact,choice_exact,recvKind_exact]

end QromOT.BatchOT.Global.HonestQPTFrame
