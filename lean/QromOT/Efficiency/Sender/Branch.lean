import QromOT.Efficiency.Sender.ControlExact

/-! # The deployed corrupt-sender branch from the two adaptive programs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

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

open CertifiedSenderControl
open HonestQPTReadWord
open HonestQPTField (Crypto)
open HonestQPTFirst (LocalWidths)

theorem sender_branch (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (R : ReadFields F sid) (A : HonestQPTField.Algebra F D) (B : Crypto F D T) (wa : LocalWidths F)
    (ht : ∀ k, (d k).table = R.fallback k)
    (decideWord : CertifiedSenderControl.Decide D sid external) (firstWord : First D sid external)
    (dp : DrawPPT D sid external decideWord) (fp : FirstPPT D sid external firstWord)
    (de : DrawExact D sid external T decideWord d I.cfg) (fe : FirstExact D sid external T firstWord d) :
    branchPPT I D sid T tail d draw fallback external {0} := by
  refine explicit_other_handle_ppt I D sid T tail d draw fallback external {0} (.inr rfl)
    W V defaultState (party_none_ppt D T w) ?_
  refine CertifiedSenderControlDeploy.explicit_sender_schedule_ppt I D sid T tail d draw fallback external W V w v
    defaultState (CertifiedSenderControl.run D sid external T R A B decideWord firstWord)
    (run_ppt D sid external T R A B decideWord firstWord W w wa dp fp) ?_
  intro j cap pos hp q m
  exact run_exact D sid external T R A B decideWord firstWord d I.cfg de fe ht j pos cap hp q m

end QromOT.BatchOT.Global.SimQPTExplicit
