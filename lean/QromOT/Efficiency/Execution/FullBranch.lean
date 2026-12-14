import QromOT.Efficiency.Execution.PassiveBranch
import QromOT.Efficiency.Simulator.Explicit.ReceiverIngress

/-! Discharging the simulator's full-corruption case. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTFrame hiding Word
open HonestQPTState (TapeFields)
open SimQPT (active view fresh honestMemory WidthFields FieldImages imported importedLend exported exportedLend
  NativeState MailCall mailCallEnc scheduleOf stateCode own normalize_state)
open SimQPT (mailRequest mailboxCommand mailboxMessage)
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

open HonestQPTSchedule (header contents inject_exact)
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)

def opCode (q : List Bool) : Fin 6 :=
  if decide (header q = [false,false]) then 1
  else if decide (header q = [false,true]) then (if HonestQPTSchedule.party q then 3 else 2)
  else if HonestQPTSchedule.party q then 5 else 4

theorem opCode_exact (D : Fields P) (q : ReceiverRuntime.Schedule P) :
    opCode (word (schedule P D) q) = mailboxCommand (.inr q) := by
  cases q with
  | deliver i => simp [opCode,(deliver_exact D i).1,mailboxCommand]
  | read i => fin_cases i <;> simp [opCode,(read_exact D _).1,(read_exact D _).2,mailboxCommand]
  | inject i m => fin_cases i <;> simp [opCode,(inject_exact D _ m).1,(inject_exact D _ m).2.1,mailboxCommand]

theorem netValue_exact (D : Fields P) (q : ReceiverRuntime.Schedule P) :
    let w := word (schedule P D) q
    (if decide (header w = [true,false]) then tag [true] (contents D w) (realReply P D).width
      else noMessage D) = mailboxMessage D (.inr q) := by
  cases q with
  | deliver i => simp [mailboxMessage,(deliver_exact D i).1,noMessage_exact]
  | read i => simp [mailboxMessage,(read_exact D i).1,noMessage_exact]
  | inject i m =>
    simp [mailboxMessage,(inject_exact D i m).1,(inject_exact D i m).2.2,realReply,word_some]

set_option maxHeartbeats 1800000 in
theorem full_branch (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits) :
    branchPPT I D sid T tail d draw fallback external Finset.univ := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hm : ComputableInPolyTime (fun x : X => x.2.1.2.headD false) E encBool := by
    unfold X E mailCallEnc encHandlerCall
    exact (headD false).comp (by fun_prop)
  have hn := (bitsReplicate false).comp (realReply_width w)
  have hs := receiver_schedule_word_ppt D T external w v
  have hh := header_lift hs
  have hp := party_lift hs
  have ho : ComputableInPolyTime (fun x : X =>
      opCode (word (schedule (F x.1.secParam) (D x.1.secParam)) (scheduleOf D external x))) E
      (encFinite (Fin 6)) :=
    (decide_eq' hh (const [false,false])).ite (const 1)
      ((decide_eq' hh (const [false,true])).ite (hp.ite (const 3) (const 2)) (hp.ite (const 5) (const 4)))
  refine explicit_full_handle_ppt I D sid T tail d draw fallback external W V defaultState
    (party_none_ppt D T w) (hn.of_enc_eq fun k => congrArg encBits (noMessage_exact (D k)).symm)
    (realReply_width w) ?_ ?_
  · refine (hm.ite ho (const 0)).of_enc_eq ?_
    intro x
    apply congrArg (encFinite (Fin 6))
    have hh' := SimQPT.schedule_flag D external x
    simp only [opCode_exact,scheduleOf,← hh']
    cases mailRequest D external x <;> rfl
  · have hj := tag_ppt (const [true]) (slice_lift hs (const 3) ((message_width w).comp hk))
      ((realReply_width w).comp hk)
    refine ((decide_eq' hh (const [true,false])).ite hj (hn.comp hk)).of_enc_eq ?_
    intro x
    apply congrArg encBits
    refine Eq.trans ?_ (netValue_exact (D x.1.secParam) (scheduleOf D external x)).symm
    unfold scheduleOf
    cases mailRequest D external x <;> rfl

end QromOT.BatchOT.Global.SimQPTExplicit
