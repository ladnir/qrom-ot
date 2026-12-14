import QromOT.Efficiency.Reduction.Codec.TickSlots
import QromOT.Efficiency.Honest.PayloadFrame

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase rows)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def senderTapeAt (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice st ((senderCoins P T D).width) (recvCoins P T D).width

theorem senderTapeAt_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    senderTapeAt T D (word (senderPrefix P T D) (d,m)) = word (recvCoins P T D) m.coins := by
  rw [senderTapeAt,word_senderPrefix]
  simpa only [word_length,List.append_assoc] using
    slice_append (word (senderCoins P T D) d) (word (recvCoins P T D) m.coins) (word (flight1Code P) m.keys ++ word (option (choice P)) m.choice ++ word (receiverPhase P D) m.phase ++ word (realReply P D) m.fromReceiver ++ word (realReply P D) m.fromSender)

def senderChoiceAt (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice st (senderChoiceOffset T D) (option (choice P)).width

theorem senderChoiceAt_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    senderChoiceAt T D (word (senderPrefix P T D) (d,m)) = word (option (choice P)) m.choice := by
  rw [senderChoiceAt,senderChoicePrefix T D d m _ le_rfl, ← word_length (option (choice P)) m.choice, List.take_length]

def senderPhaseAt (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice st (senderPhaseOffset T D) (receiverPhase P D).width

theorem senderPhaseAt_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    senderPhaseAt T D (word (senderPrefix P T D) (d,m)) = word (receiverPhase P D) m.phase := by
  rw [senderPhaseAt,senderPhasePrefix T D d m _ le_rfl, ← word_length (receiverPhase P D) m.phase, List.take_length]

def senderInboxAt (T : TapeFields P) (D : Fields P) (st : Word) : Word :=
  slice st (senderInOffset T D) (realReply P D).width

theorem senderInboxAt_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    senderInboxAt T D (word (senderPrefix P T D) (d,m)) = word (realReply P D) m.fromSender := by
  rw [senderInboxAt,senderInPrefix T D d m _ le_rfl, ← word_length (realReply P D) m.fromSender, List.take_length]

end QromOT.BatchOT.Global.CertifiedFixedCodec
