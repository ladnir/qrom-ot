import QromOT.Efficiency.Simulator.DispatchPPT
import QromOT.Efficiency.Simulator.MailboxPPT

/-! # Actual corrupt-receiver handler assembly at the strict word interface -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev receiverParam (p : PPTParam 2) : PPTParam 2 := { p with corrupted := {1} }

abbrev scheduleOf (x : MailCall D external) : ReceiverRuntime.Schedule (F x.1.secParam) :=
  match mailRequest D external x with
  | .inl _ => .read 0
  | .inr q => q

def receiverScheduledWord (x : MailCall D external) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  let k := x.1.secParam
  let q := scheduleOf D external x
  let se : (machine I sid draw k {1}).State = ReceiverRuntime.Memory (F k) :=
    congrArg QMachine.State (receiver_routed_eq I sid k)
  let st := cast se ((codec I D sid T tail draw fallback k {1}).decode x.2.2)
  let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
    (exportedLend D external k (.inr q))
  word (receiverResultCode (F k) (D k) (T k)) <$>
    lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos x.1.replyBound (sourceSchedule sid (I.enc k) q st)

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem schedule_flag (x : MailCall D external) :
    (mailRequest D external x).isRight = x.2.1.2.headD false := by
  change (if x.2.1.2.headD false then
    Sum.inr ((realWordPort F D x.1.secParam).queryDecoder.decode x.2.1.2.tail)
    else Sum.inl ((partyPort F D x.1.secParam).queryDecoder.decode x.2.1.2.tail)).isRight = _
  cases h : x.2.1.2.headD false <;> rfl

/-- The receiver-only word handler consists of its scheduled source and
the local dummy-party reply. The remaining schedule certificate applies to
the exposed typed source, with exact proofs for its active subpipelines. -/
theorem receiver_handle_ppt
    (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (partyNone : ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits)
    (netWidth : ComputableInPolyTime (fun k => (realReply (F k) (D k)).width) encUnary encUnary)
    (schedulePPT : IsOraclePPTOn (mailCallEnc D external) encBits
      (receiverScheduledWord I D sid T tail draw fallback external)) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (fun x => Step I D sid T tail draw fallback external (receiverParam x.1) x.2.1 x.2.2) := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hm : ComputableInPolyTime (fun x : X => x.2.1.2.headD false) E encBool := by
    unfold X E mailCallEnc encHandlerCall
    exact (headD false).comp (by fun_prop)
  have hp : ComputableInPolyTime (fun p : PPTParam 2 => receiverParam p)
      (encPPTParam 2) (encPPTParam 2) := by
    unfold receiverParam
    fun_prop
  have harg : ComputableInPolyTime (fun x : X => (receiverParam x.1,x.2.2))
      E (encProd (encPPTParam 2) encBits) := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hn := (normalize_state I D sid T tail draw fallback w v defaultState).comp harg
  let party (x : X) :=
    (false :: word (partyReply (F x.1.secParam) (D x.1.secParam)) none,
      (codec I D sid T tail draw fallback x.1.secParam {1}).enc
        ((codec I D sid T tail draw fallback x.1.secParam {1}).decode x.2.2))
  have hc : ComputableInPolyTime party E (encProd encBits encBits) :=
    (bitsCons (const false) (partyNone.comp hk)).prod hn
  have hWidth : ComputableInPolyTime (fun x : X => (realReply (F x.1.secParam) (D x.1.secParam)).width)
      E encUnary := netWidth.comp hk
  refine (schedule_result_ppt schedulePPT hWidth hm hc).of_eq fun x => ?_
  have hh := schedule_flag D external x
  cases h : mailRequest D external x with
  | inl q =>
    rw [h] at hh
    simp only [← hh, Sum.isRight, Bool.false_eq_true, ite_false]
    rw [party_word I D sid T tail draw fallback external (receiverParam x.1) x.2.1 x.2.2 q h]
    rfl
  | inr q =>
    rw [h] at hh
    simp only [← hh, Sum.isRight, ite_true]
    rw [receiver_word_result I D sid T tail draw fallback external x.1.secParam x.1.replyBound x.2.1 x.2.2 q h]
    have he : scheduleOf D external x = q := by unfold scheduleOf; rw [h]
    unfold receiverScheduledWord
    dsimp only
    rw [he]

end QromOT.BatchOT.Global.SimQPT
