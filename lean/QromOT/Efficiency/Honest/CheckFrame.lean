import QromOT.Efficiency.Honest.SenderActivationPPT

/-! Packed digest, packet, and tag fields for the receiving state. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField (VecWord)
open HonestQPTTags (tagVector)

variable {P : Params}

def digestAt (T : TapeFields P) (D : Fields P) (s : Word) : Word := slice s (phaseOff T D + 2) P.wb
def packetAt (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (fromSenderOff T D + 3) (packetCode P).width
def tagsAt (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (fromSenderOff T D + 3 + (packetCode P).width) (tagVector P D).width

theorem digestAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) (d : BitVec P.wb)
    (h : st.receiver = .checking d) :
    digestAt T D (word (localState P T D) st) = VecWord P.wb d := by
  have hs : word (receiverPhase P D) st.receiver = [true,false] ++ VecWord P.wb d ++
      List.replicate ((receiverPhase P D).width - 2 - P.wb) false := by
    rw [h,← checking_word]
    simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word]
    rfl
  have he := slice_append (word (sender P T D) st.sender ++ word (recvCoins P T D) st.r ++
    word (option (choice P)) st.choice ++ [true,false]) (VecWord P.wb d)
    (List.replicate ((receiverPhase P D).width - 2 - P.wb) false)
  have hlen : (VecWord P.wb d).length = P.wb := List.length_ofFn
  simpa only [digestAt,phaseOff,choiceOff,recvTapeOff,localWord_exact,localWord,
    ← sendWord_exact _ _ st.sender,hs,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc,hlen] using he

private def senderBefore (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) : Word :=
  word (sendCoins P T) st.sender.coins ++ word (option (pairs P D)) st.sender.pairs ++
    word (replyStateCode D) st.sender.sender ++ [st.sender.sentPayload]

private theorem senderBefore_length (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) :
    (senderBefore T D st).length = fromSenderOff T D := by
  simp [senderBefore,CertifiedPartyUniform.length_word,fromSenderOff,sentOff,replyOff,pairsOff]
  omega

private theorem responseFrame (T : TapeFields P) (D : Fields P) (st : OTReal.Local P)
    (f4 : P.Flight4) (h : st.sender.fromSender = some (.response f4)) :
    ∃ tail, word (localState P T D) st = senderBefore T D st ++ [true,true,false] ++ word (packetCode P) f4.1 ++
      word (tagVector P D) f4.2 ++ tail := by
  let raw := word (packetCode P) f4.1 ++ word (tagVector P D) f4.2
  let tail := List.replicate ((message P D).width - 2 - raw.length) false ++
    List.replicate ((realReply P D).width - 1 - (tag [true,false] raw (message P D).width).length) false
  have hb : word (flight4 P D) f4 = raw := by
    unfold flight4 raw
    rw [CertifiedPartyUniform.word_prod]
    rfl
  refine ⟨tail ++ word (realReply P D) st.sender.fromReceiver ++ word (recvCoins P T D) st.r ++
    word (option (choice P)) st.choice ++ word (receiverPhase P D) st.receiver,?_⟩
  simp only [localWord_exact,localWord,sendWord,h,← encodeMessage_response,hb,encodeMessage,tag,senderBefore,
    tail,raw,List.append_assoc,List.length_cons,List.length_nil,Nat.zero_add]
  rfl

theorem packetAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) (f4 : P.Flight4)
    (h : st.sender.fromSender = some (.response f4)) :
    packetAt T D (word (localState P T D) st) = word (packetCode P) f4.1 := by
  obtain ⟨tail,hh⟩ := responseFrame T D st f4 h
  have he := slice_append (senderBefore T D st ++ [true,true,false]) (word (packetCode P) f4.1)
    (word (tagVector P D) f4.2 ++ tail)
  simpa only [packetAt,hh,senderBefore_length,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word] using he

theorem tagsAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) (f4 : P.Flight4)
    (h : st.sender.fromSender = some (.response f4)) :
    tagsAt T D (word (localState P T D) st) = word (tagVector P D) f4.2 := by
  obtain ⟨tail,hh⟩ := responseFrame T D st f4 h
  have he := slice_append (senderBefore T D st ++ [true,true,false] ++ word (packetCode P) f4.1)
    (word (tagVector P D) f4.2) tail
  have ha (w : ℕ) : 1 + (1 + (1+w)) = 3+w := by omega
  simpa only [tagsAt,hh,senderBefore_length,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,Nat.add_assoc,ha] using he

end QromOT.BatchOT.Global.HonestQPTFrame
