import QromOT.Efficiency.Sender.ControlIdeal
import QromOT.Efficiency.Simulator.Explicit.ReceiverIngress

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

abbrev senderState (k : ℕ) : (explicitMachine I sid d draw k {0}).State = SenderRuntime.Memory (F k) :=
  congrArg QMachine.State (explicit_sender_routed I sid d k)

theorem senderEncoding (k : ℕ) (s : SenderRuntime.Memory (F k)) :
    (explicitCodec I D sid T tail d draw fallback k {0}).enc (cast (senderState I sid d draw k).symm s) =
      state (T k) (D k) s := by
  have h : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  change word (stateCode I D sid T tail k {0}) _ = _
  simp only [stateCode,SimQPT.nativeCode,SimQPT.codeAt,h,dite_false,word,BitCode.transfer_enc,
    Equiv.cast_apply,cast_eq]
  rfl

abbrev senderLocal (x : MailCall D external) : SenderRuntime.Memory (F x.1.secParam) :=
  cast (senderState I sid d draw x.1.secParam)
    ((explicitCodec I D sid T tail d draw fallback x.1.secParam {0}).decode x.2.2)

theorem sender_local_ppt (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits) :
    ComputableInPolyTime (fun x : MailCall D external =>
      state (T x.1.secParam) (D x.1.secParam) (senderLocal I D sid T tail d draw fallback external x))
      (mailCallEnc D external) encBits := by
  have hp : ComputableInPolyTime (roleParam {0}) (encPPTParam 2) (encPPTParam 2) := by
    unfold roleParam
    fun_prop
  have hin : ComputableInPolyTime (fun x : MailCall D external => (roleParam {0} x.1,x.2.2))
      (mailCallEnc D external) (encProd (encPPTParam 2) encBits) := by
    unfold MailCall mailCallEnc encHandlerCall
    fun_prop
  refine ((normalize_state I D sid T tail draw fallback w v defaultState).comp hin).of_enc_eq ?_
  intro x
  apply congrArg encBits
  rw [← senderEncoding I D sid T tail d draw fallback x.1.secParam]
  unfold senderLocal
  rw [cast_cast,cast_eq,explicit_normalizes]
  rfl

abbrev Run :=
  ℕ → ℕ → List Bool → List Bool → FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool)

abbrev RunPPT (run : Run D sid external) :=
  IsOraclePPTOn (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBits
    (fun p : ℕ × ℕ × List Bool × List Bool => run p.1 p.2.1 p.2.2.1 p.2.2.2)

abbrev RunExact (run : Run D sid external) :=
  ∀ (k cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)),
    (∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) →
    ∀ (q : Schedule (F k)) (m : SenderRuntime.Memory (F k)),
      run k cap (word (schedule (F k) (D k)) q) (state (T k) (D k) m) =
        result (T k) (D k) <$> lower D sid external k pos cap (senderSchedule (d k) sid (I.cfg k) q m)

def splitWord (D : Fields P) (w : List Bool) : List Bool × List Bool :=
  (true :: w.take (realReply P D).width,w.drop (realReply P D).width)

theorem splitWord_exact (T : TapeFields P) (D : Fields P) (v : Option (FS.Message P) × SenderRuntime.Memory P) :
    splitWord D (result T D v) = (true :: word (realReply P D) v.1,state T D v.2) := by
  rcases v with ⟨r,s⟩
  rw [splitWord,result,CertifiedPartyUniform.word_prod,← CertifiedPartyUniform.length_word (realReply P D) r,
    List.take_left,List.drop_left]

def wordSchedule (run : Run D sid external) (x : MailCall D external) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool × List Bool) :=
  let k := x.1.secParam
  let q := scheduleOf D external x
  splitWord (D k) <$> run k x.1.replyBound (word (schedule (F k) (D k)) q)
    (state (T k) (D k) (senderLocal I D sid T tail d draw fallback external x))

set_option maxHeartbeats 2400000 in
theorem wordSchedule_deployed (run : Run D sid external) (he : RunExact I D sid T d external run)
    (x : MailCall D external) :
    wordSchedule I D sid T tail d draw fallback external run x =
      otherScheduledWord I D sid T tail d draw fallback external {0} x := by
  dsimp only [wordSchedule]
  let k := x.1.secParam
  let q := scheduleOf D external x
  let p := roleParam {0} x.1
  let req := ((exported D external).channel k (.inr q),(exported D external).request k (.inr q))
  have hq : (exported D external).decodeQuery k req.1 req.2 = .inr q :=
    (exported D external).decodeQuery_request k (.inr q)
  have hstep : explicitStep I D sid T tail d draw fallback external p req x.2.2 =
      otherScheduledWord I D sid T tail d draw fallback external {0} x := by
    unfold explicitStep qWordHandleDep qWordHandle otherScheduledWord
    dsimp only [DepWordInterface.atParam]
    have hh : (exported D external).decodeQuery p.secParam req.1 req.2 = .inr q := hq
    rw [hh]
    rfl
  rw [← hstep,explicit_sender_word_source I D sid T tail d draw fallback external p rfl req x.2.2 q hq]
  dsimp only
  let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
    (exportedLend D external k (.inr q))
  have hp (j : ReceiverRuntime.Reg (F k) Sid) : pos (.inl j) = j.val := by
    change 0 + j.val = j.val
    exact Nat.zero_add _
  rw [he k x.1.replyBound pos hp q,Functor.map_map]
  congr 1
  funext r
  rw [splitWord_exact]
  rfl

end QromOT.BatchOT.Global.CertifiedSenderControlDeploy
