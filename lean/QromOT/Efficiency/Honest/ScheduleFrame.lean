import QromOT.Efficiency.Honest.ReceiverActivation
import QromOT.Efficiency.Honest.ScheduleWord

/-! Local frame operations for the authenticated scheduler. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTSchedule

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTFrame
open ReceiverRuntime (Schedule)

variable {P : Params}

def recvFrame (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) : Word :=
  word (recvCoins P T D) s.r ++ word (option (choice P)) s.choice ++ word (receiverPhase P D) s.receiver

theorem local_append (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    word (localState P T D) s = word (sender P T D) s.sender ++ recvFrame T D s := by
  simp only [localWord_exact,localWord,sendWord_exact,recvFrame,List.append_assoc]

theorem sender_prefix_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) :
    (word (localState P T D) s).take (sender P T D).width = word (sender P T D) s.sender := by
  rw [local_append,← CertifiedPartyUniform.length_word (sender P T D) s.sender]
  simp

theorem update_sender_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P)
    (u : ReceiverRealReads.Memory P) :
    word (sender P T D) u ++ (word (localState P T D) s).drop (sender P T D).width =
      word (localState P T D) {s with sender := u} := by
  rw [local_append T D s,local_append T D {s with sender := u},
    ← CertifiedPartyUniform.length_word (sender P T D) s.sender]
  simp [recvFrame]

private def beforeSender (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) : Word :=
  word (sendCoins P T) s.coins ++ word (option (pairs P D)) s.pairs ++
    word (replyStateCode D) s.sender ++ [s.sentPayload]

private theorem beforeSender_length (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    (beforeSender T D s).length = fromSenderOff T D := by
  simp [beforeSender,fromSenderOff,sentOff,replyOff,pairsOff,CertifiedPartyUniform.length_word,Nat.add_assoc]

private theorem send_append (T : TapeFields P) (D : Fields P)
    (s : ReceiverRealReads.Memory P) :
    word (sender P T D) s = beforeSender T D s ++ word (realReply P D) s.fromSender ++
      word (realReply P D) s.fromReceiver := by
  simp only [sendWord_exact,sendWord,beforeSender,List.append_assoc]

theorem readSender_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (tail : Word) :
    slice (word (sender P T D) s ++ tail) (fromSenderOff T D) (realReply P D).width =
      word (realReply P D) s.fromSender := by
  rw [send_append,← beforeSender_length T D s,← CertifiedPartyUniform.length_word (realReply P D) s.fromSender]
  simpa only [List.append_assoc] using
    slice_append (beforeSender T D s) (word (realReply P D) s.fromSender)
      (word (realReply P D) s.fromReceiver ++ tail)

theorem readReceiver_exact (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) (tail : Word) :
    slice (word (sender P T D) s ++ tail) (fromReceiverOff T D) (realReply P D).width =
      word (realReply P D) s.fromReceiver := by
  rw [send_append,fromReceiverOff,← beforeSender_length T D s,
    ← CertifiedPartyUniform.length_word (realReply P D) s.fromSender]
  have h := slice_append (beforeSender T D s ++ word (realReply P D) s.fromSender)
    (word (realReply P D) s.fromReceiver) tail
  simpa only [List.length_append, CertifiedPartyUniform.length_word] using h

theorem putSender_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P)
    (m : Option (FS.Message P)) :
    put (word (localState P T D) s) (fromSenderOff T D) (realReply P D).width
      (word (realReply P D) m) = word (localState P T D) {s with sender.fromSender := m} := by
  have h := put_exact (beforeSender T D s.sender) (word (realReply P D) s.sender.fromSender)
    (word (realReply P D) m) (word (realReply P D) s.sender.fromReceiver ++ recvFrame T D s)
  rw [local_append,local_append,send_append,send_append]
  change _ = beforeSender T D s.sender ++ word (realReply P D) m ++
    word (realReply P D) s.sender.fromReceiver ++ recvFrame T D s
  simpa only [beforeSender_length,CertifiedPartyUniform.length_word,List.append_assoc] using h

end QromOT.BatchOT.Global.HonestQPTSchedule
