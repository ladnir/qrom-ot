import QromOT.Efficiency.Simulator.Explicit.CorrectionFinish
import QromOT.Efficiency.Simulator.Explicit.ReceiverWords

/-! # Actual correction activation with bounded native calls and sparse output reads -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Sim CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTField HonestQPTReadWord HonestQPTFirst HonestQPTState
open HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)

def correctionProgram (k cap : ℕ)
    (seed corr labels salt other core f5 box : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) := do
  let quiet := correctionFinish (T k) (D k) core f5 box [] false
  let ok ← networkWord D sid external [true,false,false,false] cap (routedReady true)
  if ok then
    let _ ← networkWord D sid external (selectRequest (D k) (selectedChoice A B k seed labels corr)) cap (fun _ => ())
    let _ ← networkWord D sid external [true,false,true,false] cap (fun _ => ())
    let v ← networkWord D sid external (pollRequest (D k)) cap (canonicalReceiverOutput D k)
    if outputReady v then
      let f ← correctionPayloadWord D sid external R A B k seed corr labels salt (v.drop 2) other
      pure (correctionFinish (T k) (D k) core f5 box f true)
    else pure quiet
  else pure quiet

theorem correctionProgram_exact (k cap : ℕ)
    (d : Defaults (F k)) (hd : R.fallback k = d.table) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (s : ReceiverCore.Memory (F k)) (f : (F k).Flight5) (box : Option (FS.Message (F k))) :
    correctionProgram D sid external R A B k cap (word (D k).outSeed f.1) (word (choice (F k)) f.2)
      (word (rows (F k) (F k).labCode) s.r) (word (F k).outSaltCode s.ζ)
      (word (output (F k) (D k)) s.oM) (word (SimQPT.receiverCore (F k) (T k) (D k)) s)
      (word (flight5 (F k) (D k)) f) (word (realReply (F k) (D k)) box) =
    (fun (u : CorrectionResult (F k)) => word (receiverResultCode (F k) (D k) (T k)) (u.1,⟨u.2,box⟩)) <$>
      lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
        pos cap (receiverCorrection d sid s f) := by
  unfold correctionProgram
  rw [← receiver_readiness_word D sid external k pos cap,bind_map_left,explicit_correction_word_eq]
  unfold correctionPipeline
  simp only [map_bind]
  apply bind_congr
  intro st
  by_cases hr : ready st = true
  · simp only [hr,ite_true,selectedChoice_exact,selectRequest_exact,pollRequest_exact,map_bind]
    rw [← receiver_choose_unit D sid external k pos cap,bind_map_left]
    apply bind_congr
    intro _
    rw [← receiver_deliver_unit D sid external k pos cap,bind_map_left]
    apply bind_congr
    intro _
    rw [← receiver_poll_word D sid external k pos cap,bind_map_left]
    apply bind_congr
    intro out
    simp only [outputReady_exact]
    rcases out with (_ | (v | _)) | _
    · simp only [receiverOutput, Bool.false_eq_true,ite_false, correctionFinish_quiet_exact,map_pure]
    · simp only [receiverOutput,ite_true,delivered_output_word,List.drop_succ_cons,List.drop_zero]
      rw [correctionPayloadWord_exact D sid external R A B k d hd pos cap hp,bind_map_left]
      simp only [map_bind]
      apply bind_congr
      intro t
      rw [correctionFinish_active_exact]
      rfl
    · simp only [receiverOutput, Bool.false_eq_true,ite_false,correctionFinish_quiet_exact,map_pure]
    · simp only [receiverOutput, Bool.false_eq_true,ite_false,correctionFinish_quiet_exact,map_pure]
  · simp only [hr,Bool.false_eq_true,ite_false,correctionFinish_quiet_exact,map_pure]

end QromOT.BatchOT.Global.SimQPTExplicit
