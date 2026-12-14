import QromOT.Efficiency.Simulator.Explicit.ReceiverIngress
import QromOT.Efficiency.Simulator.Explicit.ReceiverWords

/-! # Active receiver dispatch through its deployed schedule and state codec -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT
open HonestQPTState (TapeFields)
open HonestQPTFrame (FieldWidths FieldValidity)
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev receiverPlanAt (x : MailCall D external) :=
  receiverPlan (scheduleOf D external x) (receiverLocalState I D sid T tail d draw fallback external x)

abbrev receiverLowerAt {α : Type} (x : MailCall D external) (u : ReceiverRuntime.Runtime (F x.1.secParam) Sid α) :=
  let k := x.1.secParam
  let q := scheduleOf D external x
  let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
    (exportedLend D external k (.inr q))
  lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k) pos x.1.replyBound u

abbrev receiverCodeAt (x : MailCall D external) :=
  receiverResultCode (F x.1.secParam) (D x.1.secParam) (T x.1.secParam)

abbrev receiverCoreAt (x : MailCall D external) :=
  (receiverLocalState I D sid T tail d draw fallback external x).core

abbrev receiverKeyBranch (x : MailCall D external) (K : (F x.1.secParam).Flight1)
    (box : Option (FS.Message (F x.1.secParam))) :=
  (fun r : CorrectionResult (F x.1.secParam) => (r.1, (⟨r.2,box⟩ : ReceiverRuntime.Memory (F x.1.secParam)))) <$>
    receiverLowerAt I D sid external x (receiverKeys (d x.1.secParam) sid (I.enc x.1.secParam)
      (receiverCoreAt I D sid T tail d draw fallback external x) K)

abbrev receiverCorrectionBranch (x : MailCall D external) (f : (F x.1.secParam).Flight5)
    (box : Option (FS.Message (F x.1.secParam))) :=
  (fun r : CorrectionResult (F x.1.secParam) => (r.1, (⟨r.2,box⟩ : ReceiverRuntime.Memory (F x.1.secParam)))) <$>
    receiverLowerAt I D sid external x (receiverCorrection (d x.1.secParam) sid
      (receiverCoreAt I D sid T tail d draw fallback external x) f)

theorem receiver_schedule_dispatch (x : MailCall D external) :
    explicitReceiverScheduledWord I D sid T tail d draw fallback external x =
      word (receiverCodeAt D T external x) <$>
        dispatchSource (receiverPlanAt I D sid T tail d draw fallback external)
          (receiverKeyBranch I D sid T tail d draw fallback external)
          (receiverCorrectionBranch I D sid T tail d draw fallback external) x := by
  unfold explicitReceiverScheduledWord receiverSchedule
  unfold dispatchSource
  change (word (receiverCodeAt D T external x) <$> receiverLowerAt I D sid external x
    (runReceiver (d x.1.secParam) sid (I.enc x.1.secParam)
      (receiverCoreAt I D sid T tail d draw fallback external x)
      (receiverPlanAt I D sid T tail d draw fallback external x))) = _
  cases h : receiverPlanAt I D sid T tail d draw fallback external x <;>
    simp only [runReceiver,receiverLowerAt,lowerRuntime_pure,lowerRuntime_map]

theorem explicit_receiver_schedule_ppt
    (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (wNet : FieldWidths F D T) (vNet : FieldValidity F D T)
    (quiet : MailCall D external → List Bool)
    (keys correction : MailCall D external → FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool))
    (hq : ComputableInPolyTime quiet (mailCallEnc D external) encBits)
    (hk : IsOraclePPTOn (mailCallEnc D external) encBits keys)
    (hc : IsOraclePPTOn (mailCallEnc D external) encBits correction)
    (hqEq : ∀ x r, receiverPlanAt I D sid T tail d draw fallback external x = .quiet r →
      quiet x = word (receiverCodeAt D T external x) r)
    (hkEq : ∀ x K box, receiverPlanAt I D sid T tail d draw fallback external x = .keys K box →
      keys x = word (receiverCodeAt D T external x) <$> receiverKeyBranch I D sid T tail d draw fallback external x K box)
    (hcEq : ∀ x f box, receiverPlanAt I D sid T tail d draw fallback external x = .correction f box →
      correction x = word (receiverCodeAt D T external x) <$>
        receiverCorrectionBranch I D sid T tail d draw fallback external x f box) :
    IsOraclePPTOn (mailCallEnc D external) encBits
      (explicitReceiverScheduledWord I D sid T tail d draw fallback external) := by
  let stage := receiverDispatchStage
    (receiverPlanAt I D sid T tail d draw fallback external) (receiverCodeAt D T external)
    (keys := receiverKeyBranch I D sid T tail d draw fallback external)
    (correction := receiverCorrectionBranch I D sid T tail d draw fallback external)
    (receiver_dispatch_tag_ppt I D sid T tail d draw fallback external w v defaultState wNet vNet)
    quiet hq keys correction hk hc hqEq hkEq hcEq
  exact stage.ppt.of_eq fun x =>
    (stage.exact x).trans (receiver_schedule_dispatch I D sid T tail d draw fallback external x).symm

end QromOT.BatchOT.Global.SimQPTExplicit
