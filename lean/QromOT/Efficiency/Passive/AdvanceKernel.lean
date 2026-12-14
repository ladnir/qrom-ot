import QromOT.Efficiency.Passive.AdvanceBack
import QromOT.Efficiency.Reduction.Codec.PassiveSchedulePPT

/-! The actual active passive-simulator transition on the word interface. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open SimQPT (active passiveStage view readiness imported importedLend)
open SimQPTExplicit (networkWord routedReady)
open HonestQPTFrame
open CertifiedFixedCodec.PassiveSchedule (isRead isDeliver party noMessage noMessage_exact)
open Turing.MultiTapeTM
open ReceiverRuntime (Schedule)

variable {P : Params}

theorem phaseHeader_inj : Function.Injective (tagWord (t := 6)) := by decide
def isPhase (D : Fields P) (s : Word) (i : Fin 6) : Bool := decide (phaseAt D s = tagWord i)
theorem isPhase_exact (D : Fields P) (s : PassiveRuntime.Active P) (i : Fin 6) :
    isPhase D (word (active P D) s) i = decide (phaseTag s.phase = i) := by
  unfold isPhase
  simp only [phaseAt_exact,phaseHeader_inj.eq_iff]

def pollSender (D : Fields P) (s : Word) : Word :=
  if isPhase D s 2 || isPhase D s 3 then response D s
  else if isPhase D s 4 || isPhase D s 5 then payload D s (pairsAt D s)
  else noMessage D

def pollReceiver (D : Fields P) (s : Word) : Word :=
  if isPhase D s 1 || isPhase D s 2 then keys D s
  else if isPhase D s 3 || isPhase D s 4 ||
    isPhase D s 5 then correction D s (choiceAt D s)
  else noMessage D


theorem pollSender_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    pollSender D (word (active P D) s) = word (realReply P D) s.fromSender := by
  simp only [pollSender,isPhase_exact]
  cases h : s.phase <;> simp [h,phaseTag,PassiveRuntime.Active.fromSender,noMessage_exact,response_exact]
  · rw [pairsAt_exact _ _ _ _ (.inl h),payload_exact]
  · rw [pairsAt_exact _ _ _ _ (.inr h),payload_exact]

theorem pollReceiver_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    pollReceiver D (word (active P D) s) = word (realReply P D) s.fromReceiver := by
  simp only [pollReceiver,isPhase_exact]
  cases h : s.phase <;> simp [h,phaseTag,PassiveRuntime.Active.fromReceiver,noMessage_exact,keys_exact]
  · rw [choiceAt_exact _ _ _ (.inr (.inr h)),correction_exact]
  · rw [choiceAt_exact _ _ _ (.inl ⟨_,h⟩),correction_exact]
  · rw [choiceAt_exact _ _ _ (.inr (.inl ⟨_,h⟩)),correction_exact]

def correctionResult (D : Fields P) (s u : Word) : Word × Word :=
  (correction D s u,update D s 3 u)

def payloadResult (D : Fields P) (s Y : Word) : Word × Word :=
  (payload D s Y,update D s 4 (choiceAt D s ++ Y))

def finishResult (D : Fields P) (s : Word) : Word × Word :=
  (noMessage D,update D s 5 (choiceAt D s ++ pairsAt D s))

theorem correctionResult_exact (D : Fields P) (s : PassiveRuntime.Active P) (u : P.Choice) :
    correctionResult D (word (active P D) s) (word (choice P) u) =
      (word (realReply P D) (some (.correction (s.v.ab,u))),word (active P D) {s with phase := .payload u}) := by
  rw [correctionResult,correction_exact]
  exact Prod.ext rfl (update_exact D s (.payload u))

theorem payloadResult_exact (D : Fields P) (s : PassiveRuntime.Active P) (u : P.Choice) (Y : P.Pairs)
    (h : s.phase = .payload u) :
    payloadResult D (word (active P D) s) (word (pairs P D) Y) =
      (word (realReply P D) (some (.payload (s.v.ζ,Y))),word (active P D) {s with phase := .finish u Y}) := by
  rw [payloadResult,payload_exact,choiceAt_exact _ _ _ (.inr (.inr h))]
  exact Prod.ext rfl (update_exact D s (.finish u Y))

theorem finishResult_exact (D : Fields P) (s : PassiveRuntime.Active P) (u : P.Choice) (Y : P.Pairs)
    (h : s.phase = .finish u Y) :
    finishResult D (word (active P D) s) =
      (word (realReply P D) none,word (active P D) {s with phase := .done u Y}) := by
  rw [finishResult,noMessage_exact,choiceAt_exact _ _ _ (.inl ⟨_,h⟩),pairsAt_exact _ _ _ _ (.inl h)]
  exact Prod.ext rfl (update_exact D s (.done u Y))

variable {F : ℕ → Params} {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def wordAdvance (k cap : ℕ) (read deliver sender : Bool) (s : Word) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (Word × Word) :=
  let d := D k
  let idle := pure (noMessage d,s)
  if read then pure (if sender then pollSender d s else pollReceiver d s,s)
  else if deliver then
    if sender then
      if isPhase d s 1 then pure (response d s,update d s 2 [])
      else if isPhase d s 3 then do
        let b ← networkWord D sid external [true,false,false,false] cap (routedReady true)
        if b then
          payloadResult d s <$> ProbOracleComp.sample (word (pairs (F k) d) <$> ProbComp.uniform (F k).Pairs)
        else idle
      else idle
    else
      if isPhase d s 0 then pure (keys d s,update d s 1 [])
      else if isPhase d s 2 then do
        let b ← networkWord D sid external [true,false,false,false] cap (routedReady false)
        if b then
          correctionResult d s <$> ProbOracleComp.sample (word (choice (F k)) <$> ProbComp.uniform (F k).Choice)
        else idle
      else if isPhase d s 4 then do
        let _ ← networkWord D sid external [true,false,true,false] cap (fun _ => ())
        pure (finishResult d s)
      else idle
  else idle

end QromOT.BatchOT.Global.PassiveQPTAdvance
