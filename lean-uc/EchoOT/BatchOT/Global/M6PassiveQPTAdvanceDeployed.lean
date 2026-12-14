import EchoOT.BatchOT.Global.M6PassiveQPTAdvanceDispatchPPT
import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverIngress
import EchoOT.BatchOT.Global.M6HonestQPTPartyPPT

/-! Connect the passive word dispatcher to the deployed sampled controller. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6PassiveQPTAdvance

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

abbrev passiveState (k : ℕ) : (explicitMachine I sid d draw k ∅).State = PassiveRuntime.Memory (I.hide k) :=
  congrArg QMachine.State (explicit_passive_routed I sid d k)

theorem passiveEncoding (k : ℕ) (s : PassiveRuntime.Memory (I.hide k)) :
    (explicitCodec I D sid T tail d draw fallback k ∅).enc (cast (passiveState I sid d draw k).symm s) =
      word (honestMemory (F k) (T k) (D k) (tail k)) s := by
  change word (stateCode I D sid T tail k ∅) _ = _
  simp only [stateCode,M6SimQPT.nativeCode,M6SimQPT.codeAt,word,BitCode.transfer_enc,
    Equiv.cast_apply,cast_eq]
  rfl

abbrev passiveLocal (x : MailCall D external) : PassiveRuntime.Memory (I.hide x.1.secParam) :=
  cast (passiveState I sid d draw x.1.secParam)
    ((explicitCodec I D sid T tail d draw fallback x.1.secParam ∅).decode x.2.2)

theorem passive_local_ppt (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits) :
    ComputableInPolyTime (fun x : MailCall D external =>
      word (honestMemory (F x.1.secParam) (T x.1.secParam) (D x.1.secParam) (tail x.1.secParam))
        (passiveLocal I D sid T tail d draw fallback external x)) (mailCallEnc D external) encBits := by
  have hp : ComputableInPolyTime (roleParam ∅) (encPPTParam 2) (encPPTParam 2) := by
    unfold roleParam
    fun_prop
  have hin : ComputableInPolyTime (fun x : MailCall D external => (roleParam ∅ x.1,x.2.2))
      (mailCallEnc D external) (encProd (encPPTParam 2) encBits) := by
    unfold MailCall mailCallEnc encHandlerCall
    fun_prop
  refine ((normalize_state I D sid T tail draw fallback w v defaultState).comp hin).of_enc_eq ?_
  intro x
  apply congrArg encBits
  rw [← passiveEncoding I D sid T tail d draw fallback x.1.secParam]
  unfold passiveLocal
  rw [cast_cast,cast_eq,explicit_normalizes]
  rfl

set_option maxHeartbeats 2000000 in
theorem wordMemory_deployed (freshView : FreshView (D := D) sid external)
    (hs : FreshExact (T := T) (tail := tail) sid external freshView d) (x : MailCall D external) :
    let k := x.1.secParam
    let q := scheduleOf D external x
    wordMemory (T := T) (tail := tail) sid external freshView k x.1.replyBound (isRead q) (isDeliver q)
        (decide (party q = 0))
        (word (honestMemory (F k) (T k) (D k) (tail k)) (passiveLocal I D sid T tail d draw fallback external x)) =
      otherScheduledWord I D sid T tail d draw fallback external ∅ x := by
  dsimp only
  let k := x.1.secParam
  let q := scheduleOf D external x
  let p := roleParam ∅ x.1
  let req := ((exported D external).channel k (.inr q),(exported D external).request k (.inr q))
  have hq : (exported D external).decodeQuery k req.1 req.2 = .inr q :=
    (exported D external).decodeQuery_request k (.inr q)
  have hstep : explicitStep I D sid T tail d draw fallback external p req x.2.2 =
      otherScheduledWord I D sid T tail d draw fallback external ∅ x := by
    unfold explicitStep qWordHandleDep qWordHandle otherScheduledWord
    dsimp only [DepWordInterface.atParam]
    have hh : (exported D external).decodeQuery p.secParam req.1 req.2 = .inr q := hq
    rw [hh]
    rfl
  rw [← hstep,explicit_passive_word_source I D sid T tail d draw fallback external p rfl req x.2.2 q hq]
  dsimp only
  let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
    (exportedLend D external k (.inr q))
  have hp (j : ReceiverRuntime.Reg (F k) Sid) : pos (.inl j) = j.val := by
    change 0 + j.val = j.val
    exact Nat.zero_add _
  rw [wordMemory_exact sid external freshView d hs k x.1.replyBound pos hp q]
  congr 1

end EchoOT.BatchOT.Global.M6PassiveQPTAdvance
