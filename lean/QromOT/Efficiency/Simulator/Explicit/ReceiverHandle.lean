import QromOT.Efficiency.Simulator.Explicit.ReceiverResult
import QromOT.Efficiency.Simulator.Receiver.Handle

/-! # Receiver word dispatch at the deployed explicit boundary -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open HonestQPTState (TapeFields)
open SimQPT (imported exported importedLend exportedLend own lowerRuntime receiverResultCode
  receiverResultSplit MailCall mailCallEnc mailRequest receiverParam scheduleOf schedule_flag
  WidthFields FieldImages schedule_result_ppt)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, SimQPT.NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem explicit_receiver_party (k cap : ℕ) (req : (exported D external).Channel × List Bool)
    (s : List Bool) (q : Fin 2 × BatchInput (F k))
    (hq : (exported D external).decodeQuery k req.1 req.2 = .inl q) :
    explicitStep I D sid T tail d draw fallback external ⟨k,cap,{1}⟩ req s =
      pure ((exported D external).reply k (.inl q) (.inl none),
        (explicitCodec I D sid T tail d draw fallback k {1}).enc
          ((explicitCodec I D sid T tail d draw fallback k {1}).decode s)) := by
  unfold explicitStep qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery k req.1 req.2 = j at hq ⊢
  subst j
  let st := (explicitCodec I D sid T tail d draw fallback k {1}).decode s
  have h : (((explicitMachine I sid d draw k {1}).handle (.inl q)).run st) = pure (.inl none,st) := rfl
  erw [h,qLowerWith_pure,map_pure]
  rfl

def explicitReceiverScheduledWord (x : MailCall D external) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  let k := x.1.secParam
  let q := scheduleOf D external x
  let st := cast (receiver_state I sid d draw k)
    ((explicitCodec I D sid T tail d draw fallback k {1}).decode x.2.2)
  let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
    (exportedLend D external k (.inr q))
  word (receiverResultCode (F k) (D k) (T k)) <$>
    lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos x.1.replyBound (receiverSchedule (d k) sid (I.enc k) q st)

theorem explicit_receiver_handle_ppt
    (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (SimQPT.stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (partyNone : ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits)
    (netWidth : ComputableInPolyTime (fun k => (realReply (F k) (D k)).width) encUnary encUnary)
    (schedulePPT : IsOraclePPTOn (mailCallEnc D external) encBits
      (explicitReceiverScheduledWord I D sid T tail d draw fallback external)) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (fun x => explicitStep I D sid T tail d draw fallback external (receiverParam x.1) x.2.1 x.2.2) := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hm : ComputableInPolyTime (fun x : X => x.2.1.2.headD false) E encBool := by
    unfold X E mailCallEnc encHandlerCall
    exact (headD false).comp (by fun_prop)
  have hp : ComputableInPolyTime (fun p : PPTParam 2 => receiverParam p) (encPPTParam 2) (encPPTParam 2) := by
    unfold receiverParam
    fun_prop
  have harg : ComputableInPolyTime (fun x : X => (receiverParam x.1,x.2.2))
      E (encProd (encPPTParam 2) encBits) := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hn := (SimQPT.normalize_state I D sid T tail draw fallback w v defaultState).comp harg
  let party (x : X) :=
    (false :: word (partyReply (F x.1.secParam) (D x.1.secParam)) none,
      (SimQPT.codec I D sid T tail draw fallback x.1.secParam {1}).enc
        ((SimQPT.codec I D sid T tail draw fallback x.1.secParam {1}).decode x.2.2))
  have hc : ComputableInPolyTime party E (encProd encBits encBits) :=
    (bitsCons (const false) (partyNone.comp hk)).prod hn
  have hw : ComputableInPolyTime (fun x : X => (realReply (F x.1.secParam) (D x.1.secParam)).width)
      E encUnary := netWidth.comp hk
  refine (schedule_result_ppt schedulePPT hw hm hc).of_eq fun x => ?_
  have hh := schedule_flag D external x
  cases h : mailRequest D external x with
  | inl q =>
    rw [h] at hh
    simp only [← hh, Sum.isRight, Bool.false_eq_true, ite_false]
    rw [explicit_receiver_party I D sid T tail d draw fallback external x.1.secParam x.1.replyBound x.2.1 x.2.2 q h,
      explicit_normalizes I D sid T tail d draw fallback]
    rfl
  | inr q =>
    rw [h] at hh
    simp only [← hh, Sum.isRight, ite_true]
    rw [explicit_receiver_result I D sid T tail d draw fallback external x.1.secParam x.1.replyBound x.2.1 x.2.2 q h]
    have he : scheduleOf D external x = q := by unfold scheduleOf; rw [h]
    unfold explicitReceiverScheduledWord
    dsimp only
    rw [he]

end QromOT.BatchOT.Global.SimQPTExplicit
