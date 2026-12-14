import QromOT.Efficiency.Honest.SenderResponse

/-! Commit sender response and payload outputs in the canonical state frame. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open Turing.MultiTapeTM

variable {P : Params}

def tapeFromSender (T : TapeFields P) (s : Word) : Word := s.take (sendCoins P T).width
def keysFromInbox (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (fromReceiverOff T D + 3) (flight1Code P).width
def pairsFromSender (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (pairsOff T + 1) (pairs P D).width
def deltaFromSender (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (replyOff T D + 1 + (flight4 P D).width) P.labCode.width
def outSeedFromInbox (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (fromReceiverOff T D + 3) D.outSeed.width
def choiceFromInbox (T : TapeFields P) (D : Fields P) (s : Word) : Word :=
  slice s (fromReceiverOff T D + 3 + D.outSeed.width) (choice P).width

theorem tapeFromSender_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    tapeFromSender T (word (sender P T D) s) = word (sendCoins P T) s.coins := by
  rw [tapeFromSender,sendWord_exact,sendWord,← CertifiedPartyUniform.length_word (sendCoins P T) s.coins]
  simp only [List.append_assoc,List.take_left]

private def inboxPre (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) : Word :=
  word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
    word (replyStateCode D) s.sender ++ [s.sentPayload] ++ word (realReply P D) s.fromSender

private theorem inboxPre_length (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    (inboxPre T D s).length = fromReceiverOff T D := by
  simp [inboxPre,fromReceiverOff,fromSenderOff,sentOff,replyOff,pairsOff,CertifiedPartyUniform.length_word]
  omega

private theorem inboxBody (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (h b : Word)
    (he : word (realReply P D) s.fromReceiver = encodeMessage P D h b) :
    ∃ z, word (sender P T D) s = inboxPre T D s ++ [true] ++ h ++ b ++ z := by
  let pad : Word := List.replicate ((message P D).width - h.length - b.length) false
  refine ⟨pad ++ List.replicate ((realReply P D).width - 1 - (tag h b (message P D).width).length) false,?_⟩
  rw [sendWord_exact,sendWord,he,encodeMessage]
  simp only [inboxPre,tag,pad,List.append_assoc,List.length_cons,List.length_nil,Nat.zero_add]

theorem keysFromInbox_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (K : P.Flight1)
    (h : s.fromReceiver = some (.keys K)) :
    keysFromInbox T D (word (sender P T D) s) = word (flight1Code P) K := by
  obtain ⟨z,hz⟩ := inboxBody T D s [false,false] (word (flight1Code P) K)
    (by rw [h,encodeMessage_keys])
  have he := slice_append (inboxPre T D s ++ [true,false,false]) (word (flight1Code P) K) z
  simpa only [keysFromInbox,hz,List.append_assoc,inboxPre_length,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,
    List.cons_append,List.nil_append] using he

theorem pairsFromSender_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (m : P.Pairs)
    (h : s.pairs = some m) :
    pairsFromSender T D (word (sender P T D) s) = word (pairs P D) m := by
  have hp : word (option (pairs P D)) s.pairs = [true] ++ word (pairs P D) m := by
    rw [h,word_some]
    simp [tag,option_width,CertifiedPartyUniform.length_word]
  have he := slice_append (word (sendCoins P T) s.coins ++ [true]) (word (pairs P D) m)
    (word (replyStateCode D) s.sender ++ [s.sentPayload] ++ word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver)
  simpa only [pairsFromSender,sendWord_exact,sendWord,hp,pairsOff,List.append_assoc,List.length_append,
    List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word] using he

theorem deltaFromSender_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P)
    (r : P.Flight4 × P.L) (h : s.sender = some r) :
    deltaFromSender T D (word (sender P T D) s) = word P.labCode r.2 := by
  have hp : word (replyStateCode D) s.sender = [true] ++ word (flight4 P D) r.1 ++ word P.labCode r.2 := by
    rw [h,word_some,CertifiedPartyUniform.word_prod]
    simp [tag,option_width,CertifiedPartyUniform.length_word,List.length_append]
  have he := slice_append (word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
    [true] ++ word (flight4 P D) r.1) (word P.labCode r.2)
    ([s.sentPayload] ++ word (realReply P D) s.fromSender ++ word (realReply P D) s.fromReceiver)
  simpa only [deltaFromSender,sendWord_exact,sendWord,hp,replyOff,pairsOff,List.append_assoc,List.length_append,
    List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,Nat.add_assoc] using he

private theorem correctionBody (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P)
    (u : P.Flight5) (h : s.fromReceiver = some (.correction u)) :
    ∃ z, word (sender P T D) s = inboxPre T D s ++ [true,false,true] ++ word D.outSeed u.1 ++ word (choice P) u.2 ++ z := by
  obtain ⟨z,hz⟩ := inboxBody T D s [false,true] (word (flight5 P D) u) (by rw [h,encodeMessage_correction])
  refine ⟨z,?_⟩
  simpa only [flight5,CertifiedPartyUniform.word_prod,List.append_assoc,List.cons_append,List.nil_append] using hz

theorem outSeedFromInbox_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P)
    (u : P.Flight5) (h : s.fromReceiver = some (.correction u)) :
    outSeedFromInbox T D (word (sender P T D) s) = word D.outSeed u.1 := by
  obtain ⟨z,hz⟩ := correctionBody T D s u h
  have he := slice_append (inboxPre T D s ++ [true,false,true]) (word D.outSeed u.1) (word (choice P) u.2 ++ z)
  simpa only [outSeedFromInbox,hz,inboxPre_length,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word] using he

theorem choiceFromInbox_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P)
    (u : P.Flight5) (h : s.fromReceiver = some (.correction u)) :
    choiceFromInbox T D (word (sender P T D) s) = word (choice P) u.2 := by
  obtain ⟨z,hz⟩ := correctionBody T D s u h
  have he := slice_append (inboxPre T D s ++ [true,false,true] ++ word D.outSeed u.1) (word (choice P) u.2) z
  have ha (w : ℕ) : 1 + (1 + (1+w)) = 3+w := by omega
  simpa only [choiceFromInbox,hz,inboxPre_length,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,Nat.add_assoc,ha] using he

end QromOT.BatchOT.Global.HonestQPTFrame
