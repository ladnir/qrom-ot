import EchoOT.BatchOT.Global.M6SenderControlExact

/-! # The deployed corrupt-sender branch from the two adaptive programs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Receiver.Rows M6Profile M6NetworkCodecs M6NetworkPorts
open M6HonestQPTFrame hiding Word
open M6HonestQPTState (TapeFields)
open M6SimQPT (active view fresh honestMemory WidthFields FieldImages imported importedLend exported exportedLend
  NativeState MailCall mailCallEnc scheduleOf stateCode own normalize_state)
open M6SimQPTExplicit
open M6FixedCodec.PassiveSchedule (isRead isDeliver party)
open M6HonestQPTSchedule (header_lift party_lift deliver_exact read_exact inject_exact)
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

open M6SenderControl
open M6HonestQPTReadWord
open M6HonestQPTField (Crypto)
open M6HonestQPTFirst (LocalWidths)

theorem sender_branch (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (R : ReadFields F sid) (A : M6HonestQPTField.Algebra F D) (B : Crypto F D T) (wa : LocalWidths F)
    (ht : ∀ k, (d k).table = R.fallback k)
    (decideWord : M6SenderControl.Decide D sid external) (firstWord : First D sid external)
    (dp : DrawPPT D sid external decideWord) (fp : FirstPPT D sid external firstWord)
    (de : DrawExact D sid external T decideWord d I.cfg) (fe : FirstExact D sid external T firstWord d) :
    branchPPT I D sid T tail d draw fallback external {0} := by
  refine explicit_other_handle_ppt I D sid T tail d draw fallback external {0} (.inr rfl)
    W V defaultState (party_none_ppt D T w) ?_
  refine M6SenderControlDeploy.explicit_sender_schedule_ppt I D sid T tail d draw fallback external W V w v
    defaultState (M6SenderControl.run D sid external T R A B decideWord firstWord)
    (run_ppt D sid external T R A B decideWord firstWord W w wa dp fp) ?_
  intro j cap pos hp q m
  exact run_exact D sid external T R A B decideWord firstWord d I.cfg de fe ht j pos cap hp q m

end EchoOT.BatchOT.Global.M6SimQPTExplicit
