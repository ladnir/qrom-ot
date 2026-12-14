import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverActivation
import EchoOT.BatchOT.Global.M6SimQPTMailboxPPT

/-! # The fully corrupt branch reuses the exact certified mailbox -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6Profile M6NetworkCodecs M6NetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open M6HonestQPTState (TapeFields)
open M6SimQPT (exported MailCall mailCallEnc mailRequest WidthFields FieldImages)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, M6SimQPT.NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem explicit_full_step_eq (k cap : ℕ)
    (q : (exported D external).Channel × List Bool) (s : List Bool) :
    explicitStep I D sid T tail d draw fallback external ⟨k,cap,Finset.univ⟩ q s =
    M6SimQPT.Step I D sid T tail draw fallback external ⟨k,cap,Finset.univ⟩ q s := by
  unfold explicitStep M6SimQPT.Step qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  rfl

theorem explicit_full_handle_ppt (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (M6SimQPT.stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (partyNone : ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits)
    (netNone : ComputableInPolyTime (fun k => word (realReply (F k) (D k)) none) encUnary encBits)
    (netWidth : ComputableInPolyTime (fun k => (realReply (F k) (D k)).width) encUnary encUnary)
    (command : ComputableInPolyTime (fun x => M6SimQPT.mailboxCommand (mailRequest D external x))
      (mailCallEnc D external) (encFinite (Fin 6)))
    (message : ComputableInPolyTime
      (fun x => M6SimQPT.mailboxMessage (D x.1.secParam) (mailRequest D external x))
      (mailCallEnc D external) encBits) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (fun x => explicitStep I D sid T tail d draw fallback external (M6SimQPT.fullParam x.1) x.2.1 x.2.2) :=
  (M6SimQPT.full_handle_ppt I D sid T tail draw fallback external w v defaultState
    partyNone netNone netWidth command message).of_eq fun x =>
      explicit_full_step_eq I D sid T tail d draw fallback external x.1.secParam x.1.replyBound x.2.1 x.2.2

end EchoOT.BatchOT.Global.M6SimQPTExplicit
