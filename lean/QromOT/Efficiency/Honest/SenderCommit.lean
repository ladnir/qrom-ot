import QromOT.Efficiency.Honest.SenderFrame

/-! Sender activation replies and state updates use the original fixed-width slots. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open Turing.MultiTapeTM

variable {P : Params}

def responseResult (T : TapeFields P) (D : Fields P) (st body : Word) : Word × Word :=
  let msg := encodeMessage P D [true,false] (body.take (flight4 P D).width)
  let saved := tag [true] body (replyStateCode D).width
  (msg,put (put st (replyOff T D) (replyStateCode D).width saved)
    (fromSenderOff T D) (realReply P D).width msg)

def payloadResult (T : TapeFields P) (D : Fields P) (st body : Word) : Word × Word :=
  let msg := encodeMessage P D [true,true] body
  (msg,put (put st (sentOff T D) 1 [true]) (fromSenderOff T D) (realReply P D).width msg)

private theorem putReply_exact (T : TapeFields P) (D : Fields P) (st : ReceiverRealReads.Memory P)
    (s : Option (P.Flight4 × P.L)) :
    put (word (sender P T D) st) (replyOff T D) (replyStateCode D).width (word (replyStateCode D) s) =
      word (sender P T D) {st with sender := s} := by
  have h := put_exact (word (sendCoins P T) st.coins ++ word (option (pairs P D)) st.pairs)
    (word (replyStateCode D) st.sender) (word (replyStateCode D) s)
    ([st.sentPayload] ++ word (realReply P D) st.fromSender ++ word (realReply P D) st.fromReceiver)
  simpa only [replyOff,pairsOff,sendWord_exact,sendWord,List.length_append,
    CertifiedPartyUniform.length_word,List.append_assoc] using h

private theorem putSent_exact (T : TapeFields P) (D : Fields P) (st : ReceiverRealReads.Memory P)
    (b : Bool) :
    put (word (sender P T D) st) (sentOff T D) 1 [b] =
      word (sender P T D) {st with sentPayload := b} := by
  have h := put_exact (word (sendCoins P T) st.coins ++ word (option (pairs P D)) st.pairs ++ word (replyStateCode D) st.sender)
    [st.sentPayload] [b] (word (realReply P D) st.fromSender ++ word (realReply P D) st.fromReceiver)
  simpa only [sentOff,replyOff,pairsOff,sendWord_exact,sendWord,List.length_append,
    List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using h

theorem putInboxSender_exact (T : TapeFields P) (D : Fields P) (st : ReceiverRealReads.Memory P)
    (o : Option (FS.Message P)) :
    put (word (sender P T D) st) (fromSenderOff T D) (realReply P D).width (word (realReply P D) o) =
      word (sender P T D) {st with fromSender := o} := by
  have h := put_exact (word (sendCoins P T) st.coins ++ word (option (pairs P D)) st.pairs ++
    word (replyStateCode D) st.sender ++ [st.sentPayload]) (word (realReply P D) st.fromSender)
    (word (realReply P D) o) (word (realReply P D) st.fromReceiver)
  simpa only [fromSenderOff,sentOff,replyOff,pairsOff,sendWord_exact,sendWord,List.length_append,
    List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using h

theorem responseResult_exact (T : TapeFields P) (D : Fields P) (st : ReceiverRealReads.Memory P)
    (s : P.Flight4 × P.L) :
    responseResult T D (word (sender P T D) st) (word ((flight4 P D).prod P.labCode) s) =
      (word (realReply P D) (some (.response s.1)),word (sender P T D)
        {st with sender := some s,fromSender := some (.response s.1)}) := by
  have hp : (word ((flight4 P D).prod P.labCode) s).take (flight4 P D).width = word (flight4 P D) s.1 := by
    rw [CertifiedPartyUniform.word_prod,← CertifiedPartyUniform.length_word (flight4 P D) s.1,List.take_left]
  simp only [responseResult,hp,encodeMessage_response,← word_some,putReply_exact,putInboxSender_exact]

theorem payloadResult_exact (T : TapeFields P) (D : Fields P) (st : ReceiverRealReads.Memory P) (Y : P.Flight6) :
    payloadResult T D (word (sender P T D) st) (word (flight6 P D) Y) =
      (word (realReply P D) (some (.payload Y)),word (sender P T D)
        {st with sentPayload := true,fromSender := some (.payload Y)}) := by
  simp only [payloadResult,encodeMessage_payload,putSent_exact,putInboxSender_exact]

end QromOT.BatchOT.Global.HonestQPTFrame
