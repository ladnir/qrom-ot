import QromOT.Efficiency.Sender.ControlResponseTime
import QromOT.Efficiency.Sender.ControlPayload

/-! # Dispatch incoming messages by simulator stage -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

variable {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
open HonestQPTReadWord
open HonestQPTField (Crypto)
open HonestQPTFirst (LocalWidths)
open QromOT.BatchOTq.Sender

variable (T : ∀ k, TapeFields (F k)) (R : ReadFields F sid) (A : HonestQPTField.Algebra F D)
  (B : Crypto F D T)


open CorruptSender
variable (draw : Decide D sid external)

def receive (j cap : ℕ) (st msg : Word) : Program D sid external :=
  let phase := phaseAt (T j) st
  if decide (phase.take 2 = [true,false]) && decide (msg.take 3 = [true,true,false]) then
    respond D sid external T draw j cap st ((phase.drop 2).take (F j).wb)
      ((msg.drop 3).take (flight4 (F j) (D j)).width)
  else if decide (phase.take 2 = [false,true]) && decide (msg.take 3 = [true,true,true]) then
    payload D sid external T R A B j cap st ((phase.drop 2).take (simFin (F j)).width)
      ((msg.drop 3).take (flight6 (F j) (D j)).width)
  else pure (idle (D j) st)

theorem receive_lift (W : WidthFields F T D H tl) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hd : DrawPPT D sid external draw)
    {cap : X → ℕ} {msg : X → Word} (hk : ComputableInPolyTime k e encUnary)
    (hc : ComputableInPolyTime cap e encUnary) (hs : ComputableInPolyTime s e encBits)
    (hm : ComputableInPolyTime msg e encBits) :
    IsOraclePPTOn e encBits (fun x =>
      receive D sid external T R A B draw (k x) (cap x) (s x) (msg x)) := by
  let phase := (project W hk hs).2.2.1
  let ht := bitsTakeWithInput phase (const 2)
  let mt := bitsTakeWithInput hm (const 3)
  let pp := bitsDropWithInput phase (const 2)
  let body := bitsDropWithInput hm (const 3)
  unfold receive
  refine IsOraclePPTOn.ite ((decide_eq' ht (const [true,false])).bool_and'
    (decide_eq' mt (const [true,true,false]))) ?_ ?_
  · exact respond_lift D sid external T draw W hd hk hc hs (bitsTakeWithInput pp (W.digest.comp hk))
      (bitsTakeWithInput body ((width_f4 W).comp hk))
  refine IsOraclePPTOn.ite ((decide_eq' ht (const [false,true])).bool_and'
    (decide_eq' mt (const [true,true,true]))) ?_ ?_
  · exact payload_lift D sid external T R A B W w wa hk hc hs (bitsTakeWithInput pp ((finWidth W).comp hk))
      (bitsTakeWithInput body ((width_f6 W).comp hk))
  exact (bitsAppend ((bitsReplicate false).comp ((replyWidth W).comp hk)) hs).isOraclePPTOn

theorem two (a b : Bool) (y : Word) (n : ℕ) : (tag [a,b] y n).take 2 = [a,b] :=
  grabTag [a,b] y n

theorem three (D : Fields P) (a b : Bool) (y : Word) :
    (encodeMessage P D [a,b] y).take 3 = [true,a,b] := by
  simp [encodeMessage,tag]

theorem message_payload {Y : Type} (c : BitCode Y) (v : Y) (D : Fields P) (a b : Bool) :
    ((encodeMessage P D [a,b] (word c v)).drop 3).take c.width = word c v := by
  simp only [encodeMessage,tag,List.append_assoc,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero,front]

theorem receive_exact [∀ k, Nonempty (F k).OutSeed]
    (d : ∀ k, Defaults (F k)) (cfg : ∀ k, SimConfig (F k))
    (he : DrawExact D sid external T draw d cfg)
    (j : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)) (cap : ℕ)
    (hp : ∀ i : ReceiverRuntime.Reg (F j) Sid, pos (.inl i) = i.val)
    (ht : (d j).table = R.fallback j) (m : SenderRuntime.Memory (F j)) (a : FS.Message (F j)) :
    receive D sid external T R A B draw j cap (state (T j) (D j) m) (word (realReply (F j) (D j)) (some a)) =
    result (T j) (D j) <$> lower D sid external j pos cap (senderRecv (d j) sid (cfg j) m a) := by
  rw [receive,(getState (T j) (D j) m).2.2.1]
  cases h : m.phase <;> cases a <;>
    simp only [start_word,checking_stage_word,waiting_word,done_word,← encodeMessage_response,
      ← encodeMessage_payload,← encodeMessage_keys,← encodeMessage_correction,two,three,
      message_payload,List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,
      and_false,false_and,and_self,decide_false,decide_true,Bool.false_and,Bool.true_and,
      ite_true,ite_false]
  all_goals try solve | simp only [senderRecv,h,lower,lowerSender_pure,map_pure,idle_exact]
  · rename_i dig f
    rw [show ((tag [true,false] (word (digestCode (F j)) dig) (senderStage (F j)).width).drop 2).take
      (F j).wb = _ from grab (digestCode (F j)) dig [true,false] (senderStage (F j)).width]
    exact respond_exact D sid external T draw d cfg he j pos cap hp m dig f h
  · rename_i z y
    rw [show ((tag [false,true] (word (simFin (F j)) z) (senderStage (F j)).width).drop 2).take
      (simFin (F j)).width = _ from grab (simFin (F j)) z [false,true] (senderStage (F j)).width]
    exact payload_exact D sid external T R A B j pos cap hp (d j) ht (cfg j) m z y h

end QromOT.BatchOT.Global.CertifiedSenderControl
