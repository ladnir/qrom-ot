import EchoOT.BatchOT.Global.M6HonestQPTScheduleFrame
import EchoOT.BatchOT.Global.M6HonestQPTWordActivation

/-! Native authentication and mailbox routing on normalized schedule words. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSchedule

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFrame hiding Word
open M6HonestQPTInstall (activeParty)
open ReceiverRuntime (Schedule)

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

abbrev Raw := FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word)

def idle (P : Params) (D : Fields P) (s : Word) : Raw :=
  pure (List.replicate (realReply P D).width false,s)

def poll (T : TapeFields P) (D : Fields P) (i : Bool) (s : Word) : Raw :=
  pure (slice s (if i then fromReceiverOff T D else fromSenderOff T D) (realReply P D).width,s)

def insertMessage (T : TapeFields P) (D : Fields P) (i : Bool) (q s : Word) : Word :=
  put s (if i then fromReceiverOff T D else fromSenderOff T D) (realReply P D).width
    (tag [true] (contents D q) (realReply P D).width)

theorem insert_word (D : Fields P) (i : Fin 2) (m : FS.Message P) :
    tag [true] (contents D (word (schedule P D) (.inject i m))) (realReply P D).width =
      word (realReply P D) (some m) := by
  rw [(inject_exact D i m).2.2]
  exact (word_some (message P D) m).symm

def senderSchedule (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : M6HonestQPTSender.OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (k : ℕ) (q s : Word) : Raw :=
  let send := M6HonestQPTSender.activation sid R A B O I sf k
  if header q = [false,true] then poll (T k) (D k) (party q) s
  else if header q = [false,false] then
    if party q then idle (F k) (D k) s else send s
  else if party q then send (insertMessage (T k) (D k) true q s) else idle (F k) (D k) s

theorem senderSchedule_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : M6HonestQPTSender.OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k limit : ℕ)
    (q : Schedule (F k)) (s : ReceiverRealReads.Memory (F k)) :
    senderSchedule sid R A B O I sf k (word (schedule (F k) (D k)) q) (word (sender (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (sender (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid (activeParty (.inr q)) limit)
          (M6HonestQPTSeed.schedule (sf k) (R.fallback k) q s) := by
  unfold senderSchedule M6HonestQPTSeed.schedule M6HonestQPTDispatch.senderWith M6HonestQPTDispatch.senderPlan
  cases q with
  | deliver i =>
    rw [(deliver_exact (D k) i).1,(deliver_exact (D k) i).2]
    fin_cases i <;> simp [idle,activeParty,ProbOracleComp.simulate_pure,
      M6PartyUniform.option_none_word,realReply,option_width]
    exact M6HonestQPTSender.activation_exact sid R A B O I sf k limit s
  | read i =>
    rw [(read_exact (D k) i).1,(read_exact (D k) i).2]
    have h₀ := readSender_exact (T k) (D k) s []
    have h₁ := readReceiver_exact (T k) (D k) s []
    simp only [List.append_nil] at h₀ h₁
    fin_cases i <;> simp [poll,ProbOracleComp.simulate_pure,h₀,h₁]
  | inject i m =>
    rw [(inject_exact (D k) i m).1,(inject_exact (D k) i m).2.1]
    fin_cases i
    · simp [idle,ProbOracleComp.simulate_pure,M6PartyUniform.option_none_word,realReply,option_width]
    · simp only [show ¬ ([true,false] : Word) = [false,true] by decide,
        show ¬ ([true,false] : Word) = [false,false] by decide,ite_false]
      have h : insertMessage (T k) (D k) true (word (schedule (F k) (D k)) (.inject 1 m))
          (word (sender (F k) (T k) (D k)) s) =
          word (sender (F k) (T k) (D k)) {s with fromReceiver := some m} := by
        simp only [insertMessage,ite_true,insert_word,sendWord_exact,fromReceiver_put]
      change M6HonestQPTSender.activation sid R A B O I sf k
        (insertMessage (T k) (D k) true (word (schedule (F k) (D k)) (.inject 1 m))
          (word (sender (F k) (T k) (D k)) s)) = _
      rw [h,M6HonestQPTSender.activation_exact]
      rfl

end EchoOT.BatchOT.Global.M6HonestQPTSchedule
