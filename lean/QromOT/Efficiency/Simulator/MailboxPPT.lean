import QromOT.Efficiency.Simulator.Mailbox

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Programmable Turing.MultiTapeTM DepWordInterface CertifiedPartyUniform
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)


variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))


abbrev MailCall := PPTParam 2 × ((exported D external).Channel × List Bool) × List Bool

abbrev mailCallEnc := encHandlerCall (encPPTParam 2) (encFinite (exported D external).Channel) encBits

abbrev mailRequest (x : MailCall D external) : AuthenticatedReceiver.Control (F x.1.secParam) :=
  (exported D external).decodeQuery x.1.secParam x.2.1.1 x.2.1.2

/-- Strict oracle-PPT for the fully corrupt activation. The input algorithms
only validate/classify the request and extract its optional injected message. -/
theorem full_handle_ppt (w : WidthFields F T D I.hide tail)
    (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (partyNone : ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits)
    (netNone : ComputableInPolyTime (fun k => word (realReply (F k) (D k)) none) encUnary encBits)
    (netWidth : ComputableInPolyTime (fun k => (realReply (F k) (D k)).width) encUnary encUnary)
    (command : ComputableInPolyTime (fun x => mailboxCommand (mailRequest D external x))
      (mailCallEnc D external) (encFinite (Fin 6)))
    (message : ComputableInPolyTime
      (fun x => mailboxMessage (D x.1.secParam) (mailRequest D external x))
      (mailCallEnc D external) encBits) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (fun x => Step I D sid T tail draw fallback external (fullParam x.1) x.2.1 x.2.2) := by
  have hk : ComputableInPolyTime (fun x : MailCall D external => x.1.secParam)
      (mailCallEnc D external) encUnary := by
    unfold mailCallEnc encHandlerCall
    fun_prop
  have hf : ComputableInPolyTime (fun p : PPTParam 2 => fullParam p)
      (encPPTParam 2) (encPPTParam 2) := by
    unfold fullParam
    fun_prop
  have hp : ComputableInPolyTime (fun x : MailCall D external => (fullParam x.1,x.2.2))
      (mailCallEnc D external) (encProd (encPPTParam 2) encBits) := by
    unfold mailCallEnc encHandlerCall
    fun_prop
  have hn := (normalize_state I D sid T tail draw fallback w v defaultState).comp hp
  have h := (mailboxWords_ppt (partyNone.comp hk) (netNone.comp hk) (netWidth.comp hk)
    command message hn).isOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel)
  exact h.of_eq (fun x => (full_program I D sid T tail draw fallback external x.1 x.2.1 x.2.2).symm)

end QromOT.BatchOT.Global.SimQPT
