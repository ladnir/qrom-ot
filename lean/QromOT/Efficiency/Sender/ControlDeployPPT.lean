import QromOT.Efficiency.Sender.ControlDeploy

/-! Connect the passive word dispatcher to the deployed sampled controller. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSenderControlDeploy

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTFrame hiding Word
open HonestQPTState (TapeFields)
open SimQPT (senderMemory WidthFields FieldImages imported importedLend exported exportedLend
  NativeState MailCall mailCallEnc scheduleOf stateCode own normalize_state)
open SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedSenderControl (lower state result)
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

set_option maxHeartbeats 1700000 in
theorem explicit_sender_schedule_ppt
    (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (run : Run D sid external) (hp : RunPPT D sid external run) (he : RunExact I D sid T d external run) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (otherScheduledWord I D sid T tail d draw fallback external {0}) := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hc : ComputableInPolyTime (fun x : X => x.1.replyBound) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hstate := sender_local_ppt I D sid T tail d draw fallback external W V defaultState
  have hq := receiver_schedule_word_ppt D T external w v
  have hr := hp.preprocess (hk.prod (hc.prod (hq.prod hstate)))
  let p := ComputableInPolyTime.fst E encBits
  let r := ComputableInPolyTime.snd E encBits
  let n := (realReply_width w).comp (hk.comp p)
  have hdec : ComputableInPolyTime (fun x : X × List Bool => splitWord (D x.1.1.secParam) x.2)
      (encProd E encBits) (encProd encBits encBits) :=
    (bitsCons (ComputableInPolyTime.const true) (bitsTakeWithInput r n)).prod (bitsDropWithInput r n)
  have hh : IsOraclePPTOn E (encProd encBits encBits) (wordSchedule I D sid T tail d draw fallback external run) :=
    hr.map_with hdec
  exact hh.of_eq (wordSchedule_deployed I D sid T tail d draw fallback external run he)

end QromOT.BatchOT.Global.CertifiedSenderControlDeploy
