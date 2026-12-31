import QromOT.Efficiency.Simulator.Explicit.ReceiverActivation
import QromOT.Efficiency.Simulator.MailboxPPT

/-! # The fully corrupt branch reuses the exact certified mailbox -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open HonestQPTState (TapeFields)
open SimQPT (exported MailCall mailCallEnc mailRequest WidthFields FieldImages)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, SimQPT.NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

-- For a fixed query the activation sees only the selected machine and its state codec.
-- Keep both abstract when eliminating the state cast.
private theorem word_step_cast {O A B : Type} {L I : A → Type} {K E : B → Type}
    {M N : QMachine O L I K E} (h : M = N) (e : M.State = N.State)
    (c : WordCodec M.State) {α : Type} (f : (R : QMachine O L I K E) → WordCodec R.State → α) :
    f N (transportCodec c (Equiv.cast e)) = f M c := by
  subst N
  rfl

-- Evaluate the three small dispatch tests before the kernel sees the lowered handlers.
private theorem full_routed (k : ℕ) :
    (Quantum.GlobalPort.routeAccess (CertifiedProfile.controller I sid k)) k Finset.univ =
    (Quantum.GlobalPort.routeAccess (explicitController I sid d k)) k Finset.univ := by
  have h₀ : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  have hs : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have hr : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  simp only [explicitController, controller, CertifiedSimLowerExec.lowerScoped,
    CertifiedProfile.controller, rawController, CertifiedSimLowerController.controller,
    CertifiedSimBudget.controller, Quantum.GlobalPort.routeAccess, h₀, hs, hr, ite_false]

theorem explicit_full_step_eq (k cap : ℕ)
    (q : (exported D external).Channel × List Bool) (s : List Bool) :
    explicitStep I D sid T tail d draw fallback external ⟨k,cap,Finset.univ⟩ q s =
    SimQPT.Step I D sid T tail draw fallback external ⟨k,cap,Finset.univ⟩ q s := by
  exact word_step_cast (full_routed I sid d k) (state_eq I sid d k k Finset.univ)
    (SimQPT.codec I D sid T tail draw fallback k Finset.univ) fun M c =>
      qWordHandle (n := 2) (fun _ _ => M)
        ((SimQPT.imported D sid external).atParam k) ((exported D external).atParam k)
        (fun _ => SimQPT.importedLend D sid external k)
        (fun _ => SimQPT.exportedLend D external k) (fun _ => SimQPT.own I sid k)
        (fun _ _ => c) ⟨k,cap,Finset.univ⟩ q s

theorem explicit_full_handle_ppt (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (SimQPT.stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (partyNone : ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits)
    (netNone : ComputableInPolyTime (fun k => word (realReply (F k) (D k)) none) encUnary encBits)
    (netWidth : ComputableInPolyTime (fun k => (realReply (F k) (D k)).width) encUnary encUnary)
    (command : ComputableInPolyTime (fun x => SimQPT.mailboxCommand (mailRequest D external x))
      (mailCallEnc D external) (encFinite (Fin 6)))
    (message : ComputableInPolyTime
      (fun x => SimQPT.mailboxMessage (D x.1.secParam) (mailRequest D external x))
      (mailCallEnc D external) encBits) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (fun x => explicitStep I D sid T tail d draw fallback external (SimQPT.fullParam x.1) x.2.1 x.2.2) :=
  (SimQPT.full_handle_ppt I D sid T tail draw fallback external w v defaultState
    partyNone netNone netWidth command message).of_eq fun x =>
      (explicit_full_step_eq I D sid T tail d draw fallback external
        x.1.secParam x.1.replyBound x.2.1 x.2.2).symm

end QromOT.BatchOT.Global.SimQPTExplicit
