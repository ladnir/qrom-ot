import QromOT.Efficiency.Reduction.Codec.Tick

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase)
open HonestQPTFrame

variable {P : Params}

theorem senderMessageTag (D : Fields P) (m : Option (FS.Message P)) :
    (word (realReply P D) m).take 3 =
      match m with
      | none => [false,false,false]
      | some (.keys _) => [true,false,false]
      | some (.response _) => [true,true,false]
      | some (.correction _) => [true,false,true]
      | some (.payload _) => [true,true,true] := by
  cases m with
  | none =>
    rw [realReply,word_option_none,option_width]
    have h : 2 ≤ (message P D).width := by change 2 ≤ 2 + _; omega
    rw [List.take_replicate,Nat.min_eq_left (by omega)]
    rfl
  | some m =>
    rw [realReply,senderOptionSome]
    unfold message
    rw [word_transfer,word_tagged_single]
    cases m
    · change (true :: (tagWord (0 : Fin 4) ++ _)).take 3 = _
      rw [show tagWord (0 : Fin 4) = [false,false] from by decide]
      rfl
    · change (true :: (tagWord (1 : Fin 4) ++ _)).take 3 = _
      rw [show tagWord (1 : Fin 4) = [true,false] from by decide]
      rfl
    · change (true :: (tagWord (2 : Fin 4) ++ _)).take 3 = _
      rw [show tagWord (2 : Fin 4) = [false,true] from by decide]
      rfl
    · change (true :: (tagWord (3 : Fin 4) ++ _)).take 3 = _
      rw [show tagWord (3 : Fin 4) = [true,true] from by decide]
      rfl

theorem senderChoicePrefix (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (n : ℕ)
    (hn : n ≤ (option (choice P)).width) :
    slice (word (senderPrefix P T D) (d,m)) (senderChoiceOffset T D) n =
      (word (option (choice P)) m.choice).take n := by
  let pre := word (senderCoins P T D) d ++
    word (recvCoins P T D) m.coins ++
    word (flight1Code P) m.keys
  let v := word (option (choice P)) m.choice
  let rest : Word := word (receiverPhase P D) m.phase ++ word (realReply P D) m.fromReceiver ++ word (realReply P D) m.fromSender
  have hp : pre.length = senderChoiceOffset T D := by
    simp only [pre,senderChoiceOffset,List.length_append,word_length]
  have hv : n ≤ v.length := by simpa only [v,word_length] using hn
  have he : slice (pre ++ v ++ rest) pre.length n = v.take n := by
    simp [slice,List.append_assoc,List.take_append_of_le_length hv]
  rw [word_senderPrefix,← hp]
  simpa only [pre,v,rest,List.append_assoc] using he

theorem senderPhasePrefix (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (n : ℕ)
    (hn : n ≤ (receiverPhase P D).width) :
    slice (word (senderPrefix P T D) (d,m)) (senderPhaseOffset T D) n =
      (word (receiverPhase P D) m.phase).take n := by
  let pre := word (senderCoins P T D) d ++
    word (recvCoins P T D) m.coins ++
    word (flight1Code P) m.keys ++
    word (option (choice P)) m.choice
  let v := word (receiverPhase P D) m.phase
  let rest : Word := word (realReply P D) m.fromReceiver ++ word (realReply P D) m.fromSender
  have hp : pre.length = senderPhaseOffset T D := by
    simp only [pre,senderPhaseOffset,senderChoiceOffset,List.length_append,word_length]
  have hv : n ≤ v.length := by simpa only [v,word_length] using hn
  have he : slice (pre ++ v ++ rest) pre.length n = v.take n := by
    simp [slice,List.append_assoc,List.take_append_of_le_length hv]
  rw [word_senderPrefix,← hp]
  simpa only [pre,v,rest,List.append_assoc] using he

theorem senderInPrefix (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (n : ℕ)
    (hn : n ≤ (realReply P D).width) :
    slice (word (senderPrefix P T D) (d,m)) (senderInOffset T D) n =
      (word (realReply P D) m.fromSender).take n := by
  let pre := word (senderCoins P T D) d ++
    word (recvCoins P T D) m.coins ++
    word (flight1Code P) m.keys ++
    word (option (choice P)) m.choice ++
    word (receiverPhase P D) m.phase ++
    word (realReply P D) m.fromReceiver
  let v := word (realReply P D) m.fromSender
  let rest : Word := []
  have hp : pre.length = senderInOffset T D := by
    simp only [pre,senderInOffset,senderOutOffset,senderPhaseOffset,senderChoiceOffset,List.length_append,word_length]
  have hv : n ≤ v.length := by simpa only [v,word_length] using hn
  have he : slice (pre ++ v ++ rest) pre.length n = v.take n := by
    simp [slice,List.append_assoc,List.take_append_of_le_length hv]
  rw [word_senderPrefix,← hp]
  simpa only [pre,v,rest,List.append_assoc,List.append_nil] using he

end QromOT.BatchOT.Global.CertifiedFixedCodec
