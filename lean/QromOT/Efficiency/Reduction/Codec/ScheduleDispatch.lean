import QromOT.Efficiency.Reduction.Codec.ScheduleRead
import QromOT.Security.FiatShamir.Key.Inline
import QromOT.Global.Receiver.PublicCaller

/-! Raw dispatch of real schedule requests to the sender reduction. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime
open ReceiverRuntime

variable {P : Params}

def senderScheduleWord (T : TapeFields P) (D : Fields P)
    (tick : Bool → Word → Word × Word) (st req : Word) : Word × Word :=
  let tag := req.take 2
  let who := slice req 2 1
  let reject := (List.replicate (realReply P D).width false,st)
  if tag = [false,true] then senderReadResult T D st (decide (who = [false]))
  else if tag = [false,false] ∧ who = [true] then tick true st
  else if tag = [true,false] ∧ who = [false] then
    let msg := true :: slice req 3 (message P D).width
    tick false (put st (senderInOffset T D) (realReply P D).width msg)
  else reject

private theorem scheduleWords (D : Fields P) (q : Schedule P) :
    ∃ tail : Word, word (schedule P D) q =
      (match q with
      | .deliver i => [false,false] ++ word partyIndex i
      | .inject i m => [true,false] ++ word partyIndex i ++ word (message P D) m
      | .read i => [false,true] ++ word partyIndex i) ++ tail := by
  unfold schedule
  rw [word_transfer,word_tagged_single]
  cases q with
  | deliver i =>
    have e : tagWord (0 : Fin 3) = [false,false] := by decide
    refine ⟨?_, ?_⟩
    swap
    change tagWord (0 : Fin 3) ++ word partyIndex i ++ _ = _
    rw [e]
  | inject i m =>
    have e : tagWord (1 : Fin 3) = [true,false] := by decide
    refine ⟨?_, ?_⟩
    swap
    change tagWord (1 : Fin 3) ++ word (partyIndex.prod (message P D)) (i,m) ++ _ = _
    change _ = [true,false] ++ word partyIndex i ++ word (message P D) m ++ _
    simp only [e,word_prod,List.append_assoc]
    rfl
  | read i =>
    have e : tagWord (2 : Fin 3) = [false,true] := by decide
    refine ⟨?_, ?_⟩
    swap
    change tagWord (2 : Fin 3) ++ word partyIndex i ++ _ = _
    rw [e]

theorem senderScheduleWord_exact (T : TapeFields P) (D : Fields P) (c : FS.KeyMemory.Coins P)
    (m : FS.KeyMemory.Memory P) (q : Schedule P)
    (tab : P.Table) (bind : P.BindTable) (hash : FS.Hashes P)
    (tick : Bool → Word → Word × Word)
    (htick : ∀ b s, tick b (word (senderPrefix P T D) (c,s)) =
      let r := FS.KeyMemory.tickAt tab bind hash b s
      (word (realReply P D) r.1,word (senderPrefix P T D) (c,r.2))) :
    senderScheduleWord T D tick (word (senderPrefix P T D) (c,m)) (word (schedule P D) q) =
      let r := FS.KeyMemory.advance ((tab,bind),hash,m) (ReceiverPublicCaller.toClassical q).native
      (word (realReply P D) r.1,word (senderPrefix P T D) (c,r.2)) := by
  obtain ⟨tail,h⟩ := scheduleWords D q
  have hn : word (realReply P D) none = List.replicate (realReply P D).width false :=
    word_option_none _
  rw [h]
  cases q with
  | read i =>
    rcases fin_two_cases i with rfl | rfl
    · simp [senderScheduleWord,slice,ReceiverPublicCaller.toClassical,ReceiverFSContext.ClassicalQuery.native,FS.KeyMemory.advance,
        senderReadResult_exact,show word partyIndex 0 = [false] from rfl]
    · simp [senderScheduleWord,slice,ReceiverPublicCaller.toClassical,ReceiverFSContext.ClassicalQuery.native,FS.KeyMemory.advance,
        senderReadResult_exact,show word partyIndex 1 = [true] from rfl]
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · simp [senderScheduleWord,slice,ReceiverPublicCaller.toClassical,ReceiverFSContext.ClassicalQuery.native,FS.KeyMemory.advance,hn,
        show word partyIndex 0 = [false] from rfl]
    · simp [senderScheduleWord,slice,ReceiverPublicCaller.toClassical,ReceiverFSContext.ClassicalQuery.native,FS.KeyMemory.advance,htick,
        show word partyIndex 1 = [true] from rfl]
  | inject i m' =>
    rcases fin_two_cases i with rfl | rfl
    · have hm : (word (message P D) m' ++ tail).take (message P D).width = word (message P D) m' := by
        rw [← word_length (message P D) m',List.take_append_of_le_length le_rfl,List.take_length]
      simp [senderScheduleWord,slice,ReceiverPublicCaller.toClassical,ReceiverFSContext.ClassicalQuery.native,FS.KeyMemory.advance,
        show word partyIndex 0 = [false] from rfl,hm,← senderOptionSome]
      rw [show word (option (message P D)) (some m') = word (realReply P D) (some m') from rfl,
        senderPutIn_exact,htick]
    · simp [senderScheduleWord,slice,ReceiverPublicCaller.toClassical,ReceiverFSContext.ClassicalQuery.native,FS.KeyMemory.advance,hn,
        show word partyIndex 1 = [true] from rfl]

end QromOT.BatchOT.Global.CertifiedFixedCodec
