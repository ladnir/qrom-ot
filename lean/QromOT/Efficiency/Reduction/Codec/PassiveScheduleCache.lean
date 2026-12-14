import QromOT.Efficiency.Reduction.Codec.PassiveScheduleFrame
import QromOT.Efficiency.Sampling.TakeWrites

/-! Buffered message fields and packed cache updates. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame

variable {P : Params}

private theorem prefixFrame (D : Fields P) (v : FS.PassiveReads.Small P)
    (p : FS.PassiveExchange.Prefix P) (hv : v.prefixData = some p) :
    ∃ post, word (passiveFront P D) (some v) =
      ([true] ++ word (prefixPatch P) v.hashes ++ [true]) ++
        word (flight1Code P) p.keys ++ word (SimQPT.digestCode P) p.digest ++
        word P.seedCode p.challenge ++ word (flight4 P D) p.reply ++ post := by
  rw [frontWord]
  simp only [frontStem,hv,senderOptionSome,prefixRecord,word_transfer,CertifiedPartyUniform.word_prod]
  exact ⟨stageWord v.stage ++ word (realReply P D) v.fromSender ++ word (realReply P D) v.fromReceiver,
    by simp only [List.cons_append,List.nil_append,List.append_assoc]; rfl⟩

theorem keysAt_exact (D : Fields P) (v : FS.PassiveReads.Small P)
    (p : FS.PassiveExchange.Prefix P) (hv : v.prefixData = some p) :
    keysAt P (word (passiveFront P D) (some v)) = word (flight1Code P) p.keys := by
  obtain ⟨post,h⟩ := prefixFrame D v p hv
  rw [h,keysAt,frontPrefixOff]
  have hp : ([true] ++ word (prefixPatch P) v.hashes ++ [true]).length = 1 + (prefixPatch P).width + 1 := by
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word]
  have he := slice_append ([true] ++ word (prefixPatch P) v.hashes ++ [true]) (word (flight1Code P) p.keys)
      (word (SimQPT.digestCode P) p.digest ++ word P.seedCode p.challenge ++ word (flight4 P D) p.reply ++ post)
  rw [hp] at he
  simpa only [List.append_assoc,CertifiedPartyUniform.length_word] using he

theorem responseAt_exact (D : Fields P) (v : FS.PassiveReads.Small P)
    (p : FS.PassiveExchange.Prefix P) (hv : v.prefixData = some p) :
    responseAt D (word (passiveFront P D) (some v)) = word (flight4 P D) p.reply := by
  obtain ⟨post,h⟩ := prefixFrame D v p hv
  let pre := [true] ++ word (prefixPatch P) v.hashes ++ [true] ++ word (flight1Code P) p.keys ++
    word (SimQPT.digestCode P) p.digest ++ word P.seedCode p.challenge
  have hp : pre.length =
      frontPrefixOff P + 1 + (flight1Code P).width + (SimQPT.digestCode P).width + P.seedCode.width := by
    simp only [pre,frontPrefixOff,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,CertifiedPartyUniform.length_word]
  rw [h,responseAt,← hp]
  simpa only [CertifiedPartyUniform.length_word] using slice_append pre (word (flight4 P D) p.reply) post

def updateFront (D : Fields P) (f stage : Word) (sender : Bool) (msg : Word) : Word :=
  f.take (stageOff D) ++ stage ++
    (if sender then msg else senderAt D f) ++ (if sender then receiverAt D f else msg)

set_option maxHeartbeats 900000 in
theorem updateSender_exact (D : Fields P) (v : FS.PassiveReads.Small P)
    (stage : FS.PassiveExchange.Stage) (m : Option (FS.Message P)) :
    updateFront D (word (passiveFront P D) (some v)) (stageWord stage) true (word (realReply P D) m) =
      word (passiveFront P D) (some {v with stage := stage,fromSender := m}) := by
  rw [updateFront,ite_eq_left (rfl : true = true),ite_eq_left (rfl : true = true),stemAt_exact,receiverAt_exact,
    frontWord D {v with stage := stage,fromSender := m}]
  rfl

set_option maxHeartbeats 900000 in
theorem updateReceiver_exact (D : Fields P) (v : FS.PassiveReads.Small P)
    (stage : FS.PassiveExchange.Stage) (m : Option (FS.Message P)) :
    updateFront D (word (passiveFront P D) (some v)) (stageWord stage) false (word (realReply P D) m) =
      word (passiveFront P D) (some {v with stage := stage,fromReceiver := m}) := by
  rw [updateFront,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,stemAt_exact,senderAt_exact,
    frontWord D {v with stage := stage,fromReceiver := m}]
  rfl

end QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule
