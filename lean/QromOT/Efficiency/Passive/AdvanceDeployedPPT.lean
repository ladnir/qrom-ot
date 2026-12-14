import QromOT.Efficiency.Passive.AdvanceDeployed

/-! Connect the passive word dispatcher to the deployed sampled controller. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTFrame hiding Word
open HonestQPTState (TapeFields)
open SimQPT (active view fresh honestMemory WidthFields FieldImages imported importedLend exported exportedLend
  NativeState MailCall mailCallEnc scheduleOf stateCode own normalize_state)
open SimQPTExplicit
open CertifiedFixedCodec.PassiveSchedule (isRead isDeliver party)
open HonestQPTSchedule (header_lift party_lift deliver_exact read_exact inject_exact)
open Turing.MultiTapeTM ComputableInPolyTime
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem scheduleRead_word (D : Fields P) (q : Schedule P) :
    decide (HonestQPTSchedule.header (word (schedule P D) q) = [false,true]) = isRead q := by
  cases q with
  | read i => simp [(read_exact D i).1,isRead]
  | deliver i => simp [(deliver_exact D i).1,isRead]
  | inject i m => simp [(inject_exact D i m).1,isRead]

theorem scheduleDeliver_word (D : Fields P) (q : Schedule P) :
    decide (HonestQPTSchedule.header (word (schedule P D) q) = [false,false]) = isDeliver q := by
  cases q with
  | read i => simp [(read_exact D i).1,isDeliver]
  | deliver i => simp [(deliver_exact D i).1,isDeliver]
  | inject i m => simp [(inject_exact D i m).1,isDeliver]

theorem scheduleSender_word (D : Fields P) (q : Schedule P) :
    (!(HonestQPTSchedule.party (word (schedule P D) q))) = decide (party q = 0) := by
  cases q with
  | read i => rw [(read_exact D i).2]; fin_cases i <;> rfl
  | deliver i => rw [(deliver_exact D i).2]; fin_cases i <;> rfl
  | inject i m => rw [(inject_exact D i m).2.1]; fin_cases i <;> rfl

set_option maxHeartbeats 1900000 in
theorem explicit_passive_schedule_ppt
    (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (freshView : FreshView (D := D) sid external)
    (freshPPT : FreshPPT sid external freshView)
    (freshExact : FreshExact (T := T) (tail := tail) sid external freshView d)
    (hu : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    (hY : IsPPTOn encUnary encBits (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (otherScheduledWord I D sid T tail d draw fallback external ∅) := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hc : ComputableInPolyTime (fun x : X => x.1.replyBound) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hstate := passive_local_ppt I D sid T tail d draw fallback external W V defaultState
  have hq := receiver_schedule_word_ppt D T external w v
  let ht := header_lift hq
  let test (tag : List Bool) := decide_eq' ht (ComputableInPolyTime.const tag)
  have hread := (test [false,true]).of_enc_eq (encD := encBool)
    (fun x => congrArg encBool (scheduleRead_word (D x.1.secParam) (scheduleOf D external x)).symm)
  have hdelivery := (test [false,false]).of_enc_eq (encD := encBool)
    (fun x => congrArg encBool (scheduleDeliver_word (D x.1.secParam) (scheduleOf D external x)).symm)
  have hsender := (bool_not.comp (party_lift hq)).of_enc_eq (encD := encBool)
    (fun x => congrArg encBool (scheduleSender_word (D x.1.secParam) (scheduleOf D external x)).symm)
  exact (wordMemory_ppt sid external w W freshView freshPPT hk hc hread hdelivery hsender hstate hu hY).of_eq
    (wordMemory_deployed I D sid T tail d draw fallback external freshView freshExact)

end QromOT.BatchOT.Global.PassiveQPTAdvance
