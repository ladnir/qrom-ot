import QromOT.Efficiency.Sender.ControlRun

/-! # Correctness of the full sender activation -/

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


open HonestQPTSchedule (header party contents header_lift party_lift deliver_exact read_exact inject_exact)

variable (start : First D sid external)

variable [∀ k, Nonempty (F k).OutSeed]
  (d : ∀ k, Defaults (F k)) (cfg : ∀ k, SimConfig (F k))
  (hd : DrawExact D sid external T draw d cfg) (hf : FirstExact D sid external T start d)
  (ht : ∀ k, (d k).table = R.fallback k)
  (j : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)) (cap : ℕ)
  (hp : ∀ i : ReceiverRuntime.Reg (F j) Sid, pos (.inl i) = i.val)
include hp ht hd hf

theorem deliver_exact_word (m : SenderRuntime.Memory (F j)) :
    deliver D sid external T R A B draw start j cap (state (T j) (D j) m) =
      result (T j) (D j) <$> lower D sid external j pos cap
        (senderSchedule (d j) sid (cfg j) (.deliver 1) m) := by
  obtain ⟨hn,hk,hp',ha,_⟩ := getState (T j) (D j) m
  simp only [deliver,hn,hk,hp',ha,senderSchedule,ite_true]
  have hs (x : FS.Message (F j)) : (word (realReply (F j) (D j)) (some x)).headD false = true := by
    rw [realReply,word_some]
    simp [tag]
  have hz : (word (realReply (F j) (D j)) none).headD false = false := by
    rw [realReply,word_none]
    simp [tag]
  cases m.phase <;> simp only [start_word,checking_stage_word,waiting_word,done_word,two,List.cons.injEq,
    Bool.true_eq_false, and_false,false_and,and_self,ite_true,ite_false]
  · exact hf j cap pos hp m
  all_goals
    cases m.fromSender <;> simp only [hs,hz,Bool.false_eq_true,ite_false,ite_true]
    · simp only [idle_exact,lower,lowerSender_pure,map_pure]
    · exact receive_exact D sid external T R A B draw d cfg hd j pos cap hp (ht j) m _

theorem run_exact (q : ReceiverRuntime.Schedule (F j)) (m : SenderRuntime.Memory (F j)) :
    run D sid external T R A B draw start j cap (word (schedule (F j) (D j)) q) (state (T j) (D j) m) =
      result (T j) (D j) <$> lower D sid external j pos cap
        (senderSchedule (d j) sid (cfg j) q m) := by
  obtain ⟨_,_,_,ha,hb⟩ := getState (T j) (D j) m
  cases q with
  | deliver i =>
    simp only [run,(deliver_exact (D j) i).1,(deliver_exact (D j) i).2]
    fin_cases i
    · simp [senderSchedule,lower,lowerSender_pure,idle_exact]
    · simpa using deliver_exact_word D sid external T R A B draw start d cfg hd hf ht j pos cap hp m
  | read i =>
    simp only [run,(read_exact (D j) i).1,(read_exact (D j) i).2,ha,hb]
    fin_cases i <;> simp [senderSchedule,lower,lowerSender_pure,result,word_prod,state]
  | inject i a =>
    simp only [run,(inject_exact (D j) i a).1,(inject_exact (D j) i a).2.1,(inject_exact (D j) i a).2.2]
    fin_cases i
    · have he : tag [true] (word (message (F j) (D j)) a) (realReply (F j) (D j)).width =
          word (realReply (F j) (D j)) (some a) := (word_some _ _).symm
      simp only [he,save_exact]
      simpa [senderSchedule] using receive_exact D sid external T R A B draw d cfg hd j pos cap hp
        (ht j) {m with fromSender := some a} a
    · simp [senderSchedule,lower,lowerSender_pure,idle_exact]

end QromOT.BatchOT.Global.CertifiedSenderControl
