import QromOT.Efficiency.Reduction.Codec.StateSlots
import QromOT.Efficiency.Honest.TagCheckFinish

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase rows)
open HonestQPTFrame HonestQPTTags
open HonestQPTField (VecWord)

variable {P : Params}

def senderDigest (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice (senderPhaseAt T D st) 2 P.wb

theorem senderDigest_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (dig : BitVec P.wb)
    (hh : m.phase = .checking dig) :
    senderDigest T D (word (senderPrefix P T D) (d,m)) = VecWord P.wb dig := by
  rw [senderDigest,senderPhaseAt_exact,hh,← checking_word]
  unfold tag
  simpa only [word_length,show ([true,false] : Word).length = 2 from rfl,
    show ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb)).width = P.wb from rfl] using
    slice_append [true,false] (VecWord P.wb dig) (List.replicate
      ((receiverPhase P D).width - 2 - (VecWord P.wb dig).length) false)

theorem responseSlot_words (D : Fields P) (f : P.Flight4) :
    ∃ rest : Word, word (realReply P D) (some (.response f)) =
      [true,true,false] ++ word (packetCode P) f.1 ++ word (tagVector P D) f.2 ++ rest := by
  rw [← encodeMessage_response,encodeMessage]
  have hc : word (flight4 P D) f = word (packetCode P) f.1 ++ word (tagVector P D) f.2 :=
    CertifiedPartyUniform.word_prod (packetCode P) (tagVector P D) f
  rw [hc]
  let body := word (packetCode P) f.1 ++ word (tagVector P D) f.2
  refine ⟨List.replicate ((message P D).width - 2 - body.length) false ++
    List.replicate ((realReply P D).width - 1 - (tag [true,false] body (message P D).width).length) false,?_⟩
  simp only [tag,body,List.append_assoc,List.length_cons,List.length_nil,Nat.zero_add]
  rfl

def senderResponsePacket (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice (senderInboxAt T D st) 3 (packetCode P).width

def senderResponseTags (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice (senderInboxAt T D st) (3 + (packetCode P).width) (tagVector P D).width

theorem senderResponsePacket_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (f : P.Flight4)
    (hf : m.fromSender = some (.response f)) :
    senderResponsePacket T D (word (senderPrefix P T D) (d,m)) = word (packetCode P) f.1 := by
  obtain ⟨rest,h⟩ := responseSlot_words D f
  rw [senderResponsePacket,senderInboxAt_exact,hf,h]
  simpa only [word_length,List.append_assoc,show ([true,true,false] : Word).length = 3 from rfl,
    show ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb)).width = P.wb from rfl] using
    slice_append [true,true,false] (word (packetCode P) f.1) (word (tagVector P D) f.2 ++ rest)

theorem senderResponseTags_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (f : P.Flight4)
    (hf : m.fromSender = some (.response f)) :
    senderResponseTags T D (word (senderPrefix P T D) (d,m)) = word (tagVector P D) f.2 := by
  obtain ⟨rest,h⟩ := responseSlot_words D f
  rw [senderResponseTags,senderInboxAt_exact,hf,h]
  have hs : ([true,true,false] ++ word (packetCode P) f.1).length = 3 + (packetCode P).width := by
    simp only [List.length_append,word_length]; rfl
  rw [← hs]
  simpa only [word_length] using
    slice_append ([true,true,false] ++ word (packetCode P) f.1) (word (tagVector P D) f.2) rest

end QromOT.BatchOT.Global.CertifiedFixedCodec
