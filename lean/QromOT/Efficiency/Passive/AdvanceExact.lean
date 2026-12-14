import QromOT.Efficiency.Passive.AdvanceKernel

/-! Exactness of the active word program after native quantum lowering. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open SimQPT (active passiveStage view readiness imported importedLend)
open SimQPTExplicit (networkWord routedReady)
open HonestQPTFrame
open CertifiedFixedCodec.PassiveSchedule (isRead isDeliver party noMessage noMessage_exact)
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev lowerAt (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ) {X : Type} :=
  lower (X := X) sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap

theorem lowerAt_bind (k cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    {X Y : Type} (q : ProbOracleComp (PassiveRuntime.Actions (F k)) X)
    (f : X → ProbOracleComp (PassiveRuntime.Actions (F k)) Y) :
    lowerAt D sid external k pos cap (q >>= f) =
      lowerAt D sid external k pos cap q >>= fun a => lowerAt D sid external k pos cap (f a) :=
  lower_bind sid _ _ pos cap q f

theorem lowerAt_map (k cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    {X Y : Type} (q : ProbOracleComp (PassiveRuntime.Actions (F k)) X) (f : X → Y) :
    lowerAt D sid external k pos cap (f <$> q) = f <$> lowerAt D sid external k pos cap q := by
  simp only [lowerAt,lower,ProbOracleComp.simulate_map,qLowerWith_map]

def encodeResult (D : Fields P) (out : Option (FS.Message P) × PassiveRuntime.Active P) : Word × Word :=
  (word (realReply P D) out.1,word (active P D) out.2)

theorem readyBind (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (dir : Bool) {X : Type} (yes no : FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) X) :
    (networkWord D sid external [true,false,false,false] cap (routedReady dir) >>= fun b => if b then yes else no) =
      (lowerAt D sid external k pos cap (PassiveRuntime.back (P := F k) .query) >>= fun a =>
        if readiness dir a then yes else no) := by
  rw [← ready_back D sid external dir k pos cap,bind_map_left]

theorem deliverBind (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ) {X : Type}
    (yes : FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) X) :
    (networkWord D sid external [true,false,true,false] cap (fun _ => ()) >>= fun _ => yes) =
      (lowerAt D sid external k pos cap (PassiveRuntime.back (P := F k) .deliver) >>= fun _ => yes) := by
  rw [← deliver_back D sid external k pos cap,bind_map_left]

private theorem idle_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    (noMessage D,word (active P D) s) = encodeResult D (none,s) := by
  unfold encodeResult
  rw [noMessage_exact]

set_option maxHeartbeats 2100000 in
theorem wordAdvance_exact (k cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (q : Schedule (F k)) (s : PassiveRuntime.Active (F k)) :
    wordAdvance D sid external k cap (isRead q) (isDeliver q) (decide (party q = 0)) (word (active (F k) (D k)) s) =
      encodeResult (D k) <$> lowerAt D sid external k pos cap (PassiveRuntime.advance q s) := by
  cases q with
  | read i =>
    by_cases h : i = 0 <;> simp [wordAdvance,isRead,party,h,PassiveRuntime.advance,lower_pure,
      encodeResult,pollSender_exact,pollReceiver_exact]
  | inject i m =>
    simp [wordAdvance,isRead,isDeliver,PassiveRuntime.advance,lower_pure,idle_exact]
  | deliver i =>
    fin_cases i <;> cases h : s.phase <;>
      simp [wordAdvance,isRead,isDeliver,party,isPhase_exact,h,phaseTag,PassiveRuntime.advance,lower_pure,
        encodeResult, noMessage_exact]
    case «0».response =>
      rw [response_exact]
      have hu : update (D k) (word (active (F k) (D k)) s) (phaseTag (PassiveRuntime.Phase.correction)) [] =
          word (active (F k) (D k)) {s with phase := .correction} := update_exact (D k) s .correction
      exact ⟨rfl,hu⟩
    case «1».keys =>
      rw [keys_exact]
      have hu : update (D k) (word (active (F k) (D k)) s) (phaseTag (PassiveRuntime.Phase.response)) [] =
          word (active (F k) (D k)) {s with phase := .response} := update_exact (D k) s .response
      exact ⟨rfl,hu⟩
    case «0».payload u =>
      rw [readyBind D sid external k pos cap true,lowerAt_bind,map_bind]
      apply bind_congr
      intro ans
      cases ans with
      | ack => simp [readiness,lower_pure,encodeResult]
      | status status =>
        cases hb : status.senderReady
        · simp [hb,readiness,lower_pure,encodeResult]
        · dsimp only
          simp only [hb,readiness,ite_true,Bool.true_eq_false,ite_false]
          rw [lowerAt_map D sid external]
          simp only [lower_sample,Functor.map_map]
          congr 1
          funext Y
          exact payloadResult_exact (D k) s u Y h
    case «1».correction =>
      rw [readyBind D sid external k pos cap false,lowerAt_bind,map_bind]
      apply bind_congr
      intro ans
      cases ans with
      | ack => simp [readiness,lower_pure,encodeResult]
      | status status =>
        cases hb : status.receiverReady
        · simp [hb,readiness,lower_pure,encodeResult]
        · dsimp only
          simp only [hb,readiness,Bool.false_eq_true,ite_false,ite_true,Bool.true_eq_false]
          rw [lowerAt_map D sid external]
          simp only [lower_sample,Functor.map_map]
          congr 1
          funext u
          exact correctionResult_exact (D k) s u
    case «1».finish u Y =>
      rw [← deliver_back D sid external k pos cap,lowerAt_map,Functor.map_map,Functor.map_map]
      congr 1
      funext a
      exact finishResult_exact (D k) s u Y h

end QromOT.BatchOT.Global.PassiveQPTAdvance
