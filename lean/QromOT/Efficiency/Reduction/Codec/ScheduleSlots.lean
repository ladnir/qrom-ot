import QromOT.Efficiency.Reduction.Codec.PartyExact
import QromOT.Efficiency.Honest.FirstUpdate

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields receiverPhase recvCoins)
open HonestQPTFrame

variable {P : Params}

def senderPhaseOffset (T : TapeFields P) (D : Fields P) : ℕ :=
  senderChoiceOffset T D + (option (choice P)).width

def senderOutOffset (T : TapeFields P) (D : Fields P) : ℕ :=
  senderPhaseOffset T D + (receiverPhase P D).width

def senderInOffset (T : TapeFields P) (D : Fields P) : ℕ :=
  senderOutOffset T D + (realReply P D).width

theorem word_senderPrefix (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    word (senderPrefix P T D) (d,m) =
      word (senderCoins P T D) d ++ word (recvCoins P T D) m.coins ++
      word (flight1Code P) m.keys ++ word (option (choice P)) m.choice ++
      word (receiverPhase P D) m.phase ++ word (realReply P D) m.fromReceiver ++
      word (realReply P D) m.fromSender := by
  simp only [senderPrefix,senderMemory,word_prod,word_transfer,Equiv.coe_fn_mk,List.append_assoc]
  rfl

theorem senderPutPhase_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (x : FS.ReceiverPhase P) :
    put (word (senderPrefix P T D) (d,m)) (senderPhaseOffset T D) (receiverPhase P D).width
      (word (receiverPhase P D) x) = word (senderPrefix P T D) (d,{m with phase := x}) := by
  let pre := word (senderCoins P T D) d ++
    word (recvCoins P T D) m.coins ++
    word (flight1Code P) m.keys ++
    word (option (choice P)) m.choice
  have hp : pre.length = senderPhaseOffset T D := by
    simp only [pre,senderPhaseOffset,senderChoiceOffset,List.length_append,word_length]
  rw [word_senderPrefix,word_senderPrefix,← hp]
  simpa only [word_length,pre,List.append_assoc] using
    put_exact pre (word (receiverPhase P D) m.phase) (word (receiverPhase P D) x) (word (realReply P D) m.fromReceiver ++ word (realReply P D) m.fromSender)

theorem senderPutOut_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (x : Option (FS.Message P)) :
    put (word (senderPrefix P T D) (d,m)) (senderOutOffset T D) (realReply P D).width
      (word (realReply P D) x) = word (senderPrefix P T D) (d,{m with fromReceiver := x}) := by
  let pre := word (senderCoins P T D) d ++
    word (recvCoins P T D) m.coins ++
    word (flight1Code P) m.keys ++
    word (option (choice P)) m.choice ++
    word (receiverPhase P D) m.phase
  have hp : pre.length = senderOutOffset T D := by
    simp only [pre,senderOutOffset,senderPhaseOffset,senderChoiceOffset,List.length_append,word_length]
  rw [word_senderPrefix,word_senderPrefix,← hp]
  simpa only [word_length,pre,List.append_assoc] using
    put_exact pre (word (realReply P D) m.fromReceiver) (word (realReply P D) x) (word (realReply P D) m.fromSender)

theorem senderPutIn_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (x : Option (FS.Message P)) :
    put (word (senderPrefix P T D) (d,m)) (senderInOffset T D) (realReply P D).width
      (word (realReply P D) x) = word (senderPrefix P T D) (d,{m with fromSender := x}) := by
  let pre := word (senderCoins P T D) d ++
    word (recvCoins P T D) m.coins ++
    word (flight1Code P) m.keys ++
    word (option (choice P)) m.choice ++
    word (receiverPhase P D) m.phase ++
    word (realReply P D) m.fromReceiver
  have hp : pre.length = senderInOffset T D := by
    simp only [pre,senderInOffset,senderOutOffset,senderPhaseOffset,senderChoiceOffset,List.length_append,word_length]
  rw [word_senderPrefix,word_senderPrefix,← hp]
  simpa only [word_length,pre,List.append_assoc,List.append_nil] using
    put_exact pre (word (realReply P D) m.fromSender) (word (realReply P D) x) ([])

end QromOT.BatchOT.Global.CertifiedFixedCodec
