import QromOT.Efficiency.Honest.PayloadRecvPPT

/-! Extract the typed receiver-payload arguments from the canonical state. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def recvSeedAt (T : TapeFields P) (D : Fields P) (state : Word) : Word :=
  let off := recvTapeOff T D + ((recvCoins P T D).width - D.outSeed.width)
  slice state off D.outSeed.width

def choiceAt (T : TapeFields P) (D : Fields P) (state : Word) : Word :=
  slice state (choiceOff T D + 1) (choice P).width

def labelAt (T : TapeFields P) (D : Fields P) (state : Word) : Word :=
  slice state (phaseOff T D + 2) (rows P P.labCode).width

def payloadSaltAt (T : TapeFields P) (D : Fields P) (state : Word) : Word :=
  slice state (fromSenderOff T D + 3) P.outSaltCode.width

def payloadCipherAt (T : TapeFields P) (D : Fields P) (state : Word) : Word :=
  slice state (fromSenderOff T D + 3 + P.outSaltCode.width) (pairs P D).width

private theorem seed_tape_tail (T : TapeFields P) (D : Fields P) (r : RecvCoins P) :
    ∃ pre : Word, word (recvCoins P T D) r = pre ++ word D.outSeed r.ab ∧
      pre.length = (recvCoins P T D).width - D.outSeed.width := by
  let pre := word (rows P zmod2Code) r.b ++ word (rows P T.keygen) r.key ++
    word (rows P P.padCode) r.z ++ word (rows P P.padCode) r.d ++ word P.seedCode r.ρ
  have h : word (recvCoins P T D) r = pre ++ word D.outSeed r.ab := recvTapeWord_exact T D r
  refine ⟨pre,h,?_⟩
  have he := congrArg List.length h
  simp only [List.length_append,CertifiedPartyUniform.length_word] at he
  omega

theorem recvSeedAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) :
    recvSeedAt T D (word (localState P T D) st) = word D.outSeed st.r.ab := by
  obtain ⟨pre,hp,hl⟩ := seed_tape_tail T D st.r
  have he := slice_append (word (sender P T D) st.sender ++ pre) (word D.outSeed st.r.ab)
    (word (option (choice P)) st.choice ++ word (receiverPhase P D) st.receiver)
  simpa only [recvSeedAt,recvTapeOff,localWord_exact,localWord,← sendWord_exact _ _ st.sender,
    hp,List.length_append,hl,CertifiedPartyUniform.length_word,List.append_assoc] using he

theorem choiceAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) (σ : P.Choice)
    (hs : st.choice = some σ) :
    choiceAt T D (word (localState P T D) st) = word (choice P) σ := by
  have hs' : word (option (choice P)) st.choice = [true] ++ word (choice P) σ := by
    rw [hs,word_some]
    simp [tag,option_width,CertifiedPartyUniform.length_word]
  have he := slice_append
    (word (sender P T D) st.sender ++ word (recvCoins P T D) st.r ++ [true])
    (word (choice P) σ) (word (receiverPhase P D) st.receiver)
  simpa only [choiceAt,choiceOff,recvTapeOff,localWord_exact,localWord,← sendWord_exact _ _ st.sender,
    hs',List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using he

theorem waiting_word (D : Fields P) (lab : P.Row → P.L) :
    tag [false,true] (word (rows P P.labCode) lab) (receiverPhase P D).width =
      word (receiverPhase P D) (.waiting lab) := by
  change _ = word (BitCode.tagged (phaseCodec D)) ⟨(2 : Fin 4),lab⟩
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => phaseCodec D) 0 2 lab]
  have hh : CertifiedPartyUniform.tagWord (2 : Fin 4) = [false,true] := by decide
  have hw : (receiverPhase P D).width = 2 + BitCode.supWidth (Equiv.refl _) (phaseCodec D) := rfl
  rw [hh,hw]
  have hz : (phaseCodec D 2).width = (rows P P.labCode).width := rfl
  rw [hz]
  simp only [tag,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

theorem labelAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P)
    (lab : P.Row → P.L) (hs : st.receiver = .waiting lab) :
    labelAt T D (word (localState P T D) st) = word (rows P P.labCode) lab := by
  have hs' : word (receiverPhase P D) st.receiver =
      [false,true] ++ word (rows P P.labCode) lab ++
        List.replicate ((receiverPhase P D).width - 2 - (rows P P.labCode).width) false := by
    rw [hs,← waiting_word]
    simp [tag,CertifiedPartyUniform.length_word]
  have he := slice_append (word (sender P T D) st.sender ++ word (recvCoins P T D) st.r ++
    word (option (choice P)) st.choice ++ [false,true]) (word (rows P P.labCode) lab)
    (List.replicate ((receiverPhase P D).width - 2 - (rows P P.labCode).width) false)
  simpa only [labelAt,phaseOff,choiceOff,recvTapeOff,localWord_exact,localWord,
    ← sendWord_exact _ _ st.sender,hs',List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc] using he

private theorem payloadWord_prefix (D : Fields P) (Y : P.Flight6) :
    ∃ tail : Word, word (realReply P D) (some (.payload Y)) =
      [true,true,true] ++ word P.outSaltCode Y.1 ++ word (pairs P D) Y.2 ++ tail := by
  rw [← encodeMessage_payload,encodeMessage,CertifiedPartyUniform.word_prod]
  let raw := word P.outSaltCode Y.1 ++ word (pairs P D) Y.2
  refine ⟨List.replicate ((message P D).width - 2 - raw.length) false ++
    List.replicate ((realReply P D).width - 1 - (tag [true,true] raw (message P D).width).length) false,?_⟩
  simp only [tag,raw,List.append_assoc,List.length_cons,List.length_nil,Nat.zero_add]
  rfl

private def senderPre (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) : Word :=
  word (sendCoins P T) st.sender.coins ++ word (option (pairs P D)) st.sender.pairs ++
    word (replyStateCode D) st.sender.sender ++ [st.sender.sentPayload]

private theorem senderPre_length (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) :
    (senderPre T D st).length = fromSenderOff T D := by
  simp [senderPre,CertifiedPartyUniform.length_word,fromSenderOff,sentOff,replyOff,pairsOff]
  omega

private def senderPost (T : TapeFields P) (D : Fields P) (st : OTReal.Local P) : Word :=
  word (realReply P D) st.sender.fromReceiver ++ word (recvCoins P T D) st.r ++
    word (option (choice P)) st.choice ++ word (receiverPhase P D) st.receiver

private theorem payloadFrame (T : TapeFields P) (D : Fields P) (st : OTReal.Local P)
    (Y : P.Flight6) (hy : st.sender.fromSender = some (.payload Y)) :
    ∃ tail, word (localState P T D) st = senderPre T D st ++ [true,true,true] ++
      word P.outSaltCode Y.1 ++ word (pairs P D) Y.2 ++ tail := by
  obtain ⟨tail,ht⟩ := payloadWord_prefix D Y
  refine ⟨tail ++ senderPost T D st,?_⟩
  simp only [senderPre,senderPost,localWord_exact,localWord,sendWord,hy,ht,List.append_assoc]

theorem payloadSaltAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P)
    (Y : P.Flight6) (hy : st.sender.fromSender = some (.payload Y)) :
    payloadSaltAt T D (word (localState P T D) st) = word P.outSaltCode Y.1 := by
  obtain ⟨tail,hh⟩ := payloadFrame T D st Y hy
  have he := slice_append (senderPre T D st ++ [true,true,true]) (word P.outSaltCode Y.1)
    (word (pairs P D) Y.2 ++ tail)
  simpa only [payloadSaltAt,hh,senderPre_length,List.length_append,
    List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,List.append_assoc] using he

theorem payloadCipherAt_exact (T : TapeFields P) (D : Fields P) (st : OTReal.Local P)
    (Y : P.Flight6) (hy : st.sender.fromSender = some (.payload Y)) :
    payloadCipherAt T D (word (localState P T D) st) = word (pairs P D) Y.2 := by
  obtain ⟨tail,hh⟩ := payloadFrame T D st Y hy
  have he := slice_append (senderPre T D st ++ [true,true,true] ++ word P.outSaltCode Y.1)
    (word (pairs P D) Y.2) tail
  have ha (w : ℕ) : 1 + (1 + (1+w)) = 3+w := by omega
  simpa only [payloadCipherAt,hh,senderPre_length,List.length_append,
    List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word,List.append_assoc,Nat.add_assoc,ha] using he

end QromOT.BatchOT.Global.HonestQPTFrame
