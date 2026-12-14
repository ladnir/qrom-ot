import QromOT.Efficiency.Simulator.Explicit.ReceiverSlots
import QromOT.Efficiency.Simulator.Explicit.ReceiverHandle
import QromOT.Efficiency.Honest.Requests

/-! # Uniform words entering the actual deployed receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT
open HonestQPTState (TapeFields)
open HonestQPTFrame (FieldWidths FieldValidity schedule_normalize schedule_default_ppt)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev receiverLocalState (x : MailCall D external) : ReceiverRuntime.Memory (F x.1.secParam) :=
  cast (receiver_state I sid d draw x.1.secParam)
    ((explicitCodec I D sid T tail d draw fallback x.1.secParam {1}).decode x.2.2)

theorem receiver_state_word_ppt (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits) :
    ComputableInPolyTime (fun x : MailCall D external =>
      word (receiverMemory (F x.1.secParam) (T x.1.secParam) (D x.1.secParam))
        (receiverLocalState I D sid T tail d draw fallback external x)) (mailCallEnc D external) encBits := by
  have hp : ComputableInPolyTime receiverParam (encPPTParam 2) (encPPTParam 2) := by
    unfold receiverParam
    fun_prop
  have hin : ComputableInPolyTime (fun x : MailCall D external => (receiverParam x.1,x.2.2))
      (mailCallEnc D external) (encProd (encPPTParam 2) encBits) := by
    unfold MailCall mailCallEnc encHandlerCall
    fun_prop
  refine ((normalize_state I D sid T tail draw fallback w v defaultState).comp hin).of_enc_eq ?_
  intro x
  apply congrArg encBits
  rw [← explicit_receiver_codec I D sid T tail d draw fallback x.1.secParam]
  unfold receiverLocalState
  rw [cast_cast,cast_eq,explicit_normalizes]
  rfl

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem receiver_schedule_word_ppt (w : FieldWidths F D T) (v : FieldValidity F D T) :
    ComputableInPolyTime (fun x : MailCall D external =>
      word (schedule (F x.1.secParam) (D x.1.secParam)) (scheduleOf D external x))
      (mailCallEnc D external) encBits := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hraw : ComputableInPolyTime (fun x : X => x.2.1.2) E encBits := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hn := (schedule_normalize w v).comp (hk.prod ((ComputableInPolyTime.tail (encA := encBool)).comp hraw))
  have hh : ComputableInPolyTime (fun x : X => x.2.1.2.headD false) E encBool :=
    (headD false).comp hraw
  refine (hh.ite hn ((schedule_default_ppt w).comp hk)).of_enc_eq ?_
  intro x
  apply congrArg encBits
  change word (schedule (F x.1.secParam) (D x.1.secParam))
      (match (if x.2.1.2.headD false then
        Sum.inr ((realWordPort F D x.1.secParam).queryDecoder.decode x.2.1.2.tail)
        else Sum.inl ((partyPort F D x.1.secParam).queryDecoder.decode x.2.1.2.tail)) with
        | .inl _ => .read 0
        | .inr q => q) = _
  cases h : x.2.1.2.headD false <;> simp only [Bool.false_eq_true,ite_false,ite_true,Function.comp_def]
  rfl

theorem receiver_dispatch_tag_ppt (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (wNet : FieldWidths F D T) (vNet : FieldValidity F D T) :
    ComputableInPolyTime (fun x : MailCall D external =>
      (receiverPlan (scheduleOf D external x) (receiverLocalState I D sid T tail d draw fallback external x)).tag)
      (mailCallEnc D external) (encFinite (Fin 3)) := by
  have hk : ComputableInPolyTime (fun x : MailCall D external => x.1.secParam)
      (mailCallEnc D external) encUnary := by
    unfold mailCallEnc encHandlerCall
    fun_prop
  have hs := receiver_state_word_ppt I D sid T tail d draw fallback external w v defaultState
  have hq := receiver_schedule_word_ppt D T external wNet vNet
  exact receiverPlan_tag_ppt (receiverPhase_ppt w hk hs) (receiverInbox_ppt w hk hs)
    ((requestWordTag_ppt.comp hq).of_enc_eq fun x => congrArg (encFinite (Fin 3 × Fin 3))
      (requestWordTag_exact (D x.1.secParam) (scheduleOf D external x)).symm)

end QromOT.BatchOT.Global.SimQPTExplicit
