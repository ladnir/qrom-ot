import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Reduction.Codec.WarmSendExact
import QromOT.Efficiency.Reduction.Codec.PassiveScheduleCache

/-! Word kernel for passive delivery, retaining the writes and cache fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform HonestQPTFrame
open HonestQPTState (TapeFields)
open ReceiverRuntime (Schedule)
open CertifiedFixed (scheduleHonest)
open private innerDeliver from QromOT.Efficiency.Reduction.HonestMachine

variable {P : Params} {H : RowHiding P}

def warmWord (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (ready warm : Word) : Word :=
  let cold := honestCoins P T D tail
  let hot := (honestWrites P matrix).prod (honestWarm P D)
  [true] ++ (ready.take (honestWrites P matrix).width ++ warm) ++
    List.replicate (max cold.width hot.width - hot.width) false

theorem warmWord_exact (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (w : Writes P) (s s' : Warm P) :
    warmWord T D tail matrix (word ((honestWrites P matrix).prod (honestWarm P D)) (w,s))
        (word (honestWarm P D) s') =
      word (honestInner P T D tail matrix) (.inr (w,s')) := by
  unfold warmWord honestInner
  rw [word_sum_inr,CertifiedPartyUniform.word_prod,CertifiedPartyUniform.word_prod,
    ← CertifiedPartyUniform.length_word (honestWrites P matrix) w,List.take_left]

def warmFinish (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (sender : Bool) (front ready : Word) (result : Word × Word) : Word × Word :=
  let reply := decodeWarm D result.1
  (reply,warmWord T D tail matrix ready result.2 ++
    if reply.headD false then updateFront D front [false,true] sender reply else front)

private theorem warmFinish_exact (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (i : Fin 2) (v : FS.PassiveReads.Small P) (hv : v.stage = .rest)
    (w : Writes P) (s : Warm P) (result : NetR P × Warm P) :
    warmFinish T D tail matrix (decide (i = 0)) (word (passiveFront P D) (some v))
        (word ((honestWrites P matrix).prod (honestWarm P D)) (w,s)) (warmResultWord D result) =
      let m := result.1.bind FS.ReceiverExchange.decode
      let v' := m.elim v fun x =>
        if i = 0 then {v with fromSender := some x} else {v with fromReceiver := some x}
      (word (realReply P D) m,word (honestPrefix P T D tail matrix) (.inr (w,result.2),some v')) := by
  dsimp only [warmFinish,warmResultWord]
  rw [decodeWarm_exact,warmWord_exact]
  simp only [honestPrefix,CertifiedPartyUniform.word_prod]
  cases h : result.1.bind FS.ReceiverExchange.decode with
  | none => simp only [realReply,isSomeWord,Option.isSome_none,Bool.false_eq_true,ite_false,Option.elim_none]
  | some m =>
    by_cases hi : i = 0
    · simp only [realReply,isSomeWord,Option.isSome_some,ite_true,hi,decide_true,Option.elim_some]
      rw [← show stageWord FS.PassiveExchange.Stage.rest = [false,true] from rfl]
      erw [updateSender_exact]
      rw [hv]
    · simp only [realReply,isSomeWord,Option.isSome_some,ite_true,hi,decide_false,
        ite_false,Option.elim_some]
      rw [← show stageWord FS.PassiveExchange.Stage.rest = [false,true] from rfl]
      erw [updateReceiver_exact]
      rw [hv]

def scheduleWord (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (read deliver sender : Bool) (z ready : Word) (draw : ProbComp (Word × Word)) : ProbComp (Word × Word) :=
  let width := (honestInner P T D tail matrix).width
  let inner := z.take width
  let front := z.drop width
  let idle := pure (noMessage D,z)
  let tag := stageAt D front
  if read then pure (if sender then senderAt D front else receiverAt D front,z)
  else if deliver && prefixPresent front P then
    if tag = [false,false] then
      if sender then idle else
        let msg := encodeMessage P D [false,false] (keysAt P front)
        pure (msg,inner ++ updateFront D front [true,false] false msg)
    else if tag = [true,false] then
      if sender then
        let msg := encodeMessage P D [true,false] (responseAt D front)
        pure (msg,inner ++ updateFront D front [false,true] true msg)
      else idle
    else warmFinish T D tail matrix sender front ready <$> draw
  else idle

private theorem innerDeliver_warm_any [Nonempty P.Table] (tab : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (i : Fin 2) (st : State H) :
    let p := readyValue H tab.main tab.bind ch st
    (innerDeliver H tab ch i).run st =
      (fun r => (r.1,Sum.inr (p.1,r.2))) <$> warmNet (.deliver i) p.2 := by
  dsimp only
  rw [warmNet_eq (.deliver i) _ QromOT.BatchOTq.dfltTable (fun _ => 0),Functor.map_map]
  simp only [innerDeliver,StateT.run,bind_pure_comp,Prod.map,id_eq]

set_option maxHeartbeats 1800000 in
theorem scheduleWord_exact [Nonempty P.Table]
    (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (matrix : BitCode P.RowPub)
    (tab : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (q : Schedule P)
    (v : FS.PassiveReads.Small P) (st : State H) :
    let p := readyValue H tab.main tab.bind ch st
    let read := match q with | .read _ => true | _ => false
    let deliver := match q with | .deliver _ => true | _ => false
    let i := match q with | .read i | .deliver i | .inject i _ => i
    scheduleWord T D tail matrix read deliver (decide (i = 0))
      (word (honestPrefix P T D tail matrix) (st,some v))
      (word ((honestWrites P matrix).prod (honestWarm P D)) p) (warmResultWord D <$> warmNet (.deliver i) p.2) =
      (fun ((a,v'),st') => (word (realReply P D) a,word (honestPrefix P T D tail matrix) (st',some v'))) <$>
        (scheduleHonest H tab ch q v).run st := by
  dsimp only
  unfold scheduleWord
  have hw := CertifiedPartyUniform.length_word (honestInner P T D tail matrix) st
  have ht := List.take_left (l₁ := word (honestInner P T D tail matrix) st)
    (l₂ := word (passiveFront P D) (some v))
  have hd := List.drop_left (l₁ := word (honestInner P T D tail matrix) st)
    (l₂ := word (passiveFront P D) (some v))
  rw [hw] at ht hd
  simp only [honestPrefix,CertifiedPartyUniform.word_prod,ht,hd,prefixPresent_exact,stageAt_exact]
  cases q with
  | read i =>
    by_cases hi : i = 0 <;> simp [scheduleHonest,StateT.run_pure,hi,senderAt_exact,receiverAt_exact]
  | inject i m =>
    simp [scheduleHonest,StateT.run_pure,noMessage_exact]
  | deliver i =>
    cases hp : v.prefixData with
    | none =>
      simp [scheduleHonest,FS.PassiveExchange.deliveryWith,hp,noMessage_exact,StateT.run_pure]
    | some p =>
      cases hv : v.stage
      · by_cases hi : i = 0
        ·
          simp [scheduleHonest,FS.PassiveExchange.deliveryWith,hp,hv,hi,stageWord,
            noMessage_exact,StateT.run_pure]
        · have hh : i = 1 := by fin_cases i <;> simp_all
          simp [scheduleHonest,FS.PassiveExchange.deliveryWith,hp,hv,hh,stageWord, keysAt_exact _ _ _ hp,encodeMessage_keys,StateT.run_pure]
          rw [← show stageWord FS.PassiveExchange.Stage.response = [true,false] from rfl,updateReceiver_exact,hp]
      · by_cases hi : i = 0 <;>
          simp [scheduleHonest,FS.PassiveExchange.deliveryWith,hp,hv,hi,stageWord,
            responseAt_exact _ _ _ hp,encodeMessage_response,StateT.run_pure,noMessage_exact]
        rw [← show stageWord FS.PassiveExchange.Stage.rest = [false,true] from rfl,updateSender_exact,hp]
      · simp only [Option.isSome_some,Bool.true_and,ite_true,stageWord,Bool.false_eq_true,ite_false]
        simp only [show ([false,true] : Word) ≠ [false,false] by decide,
          show ([false,true] : Word) ≠ [true,false] by decide,ite_false]
        unfold scheduleHonest FS.PassiveExchange.deliveryWith
        rw [hp,hv]
        simp only [StateT.run_map,bind_pure_comp,innerDeliver_warm_any,
          Functor.map_map]
        congr 1
        funext res
        simpa only [hp,hv,honestPrefix,CertifiedPartyUniform.word_prod] using
          warmFinish_exact T D tail matrix i v hv (readyValue H tab.main tab.bind ch st).1
            (readyValue H tab.main tab.bind ch st).2 res

end QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule
