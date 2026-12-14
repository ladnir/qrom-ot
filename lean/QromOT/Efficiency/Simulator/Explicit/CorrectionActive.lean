import QromOT.Efficiency.Simulator.Explicit.CorrectionPPT
import QromOT.Efficiency.Simulator.Explicit.KeysActive

/-! # Native correction activation on the decoded receiver state and inbox -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTField HonestQPTReadWord HonestQPTFirst HonestQPTState
open HonestQPTFrame (FieldWidths slice slice_lift slice_append encodeMessage_correction encodeMessage tag)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)

def correctionOnWords (k cap : ℕ) (q s : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  let box := receiverInputWord (D k) q (receiverBoxSlice (T k) (D k) s)
  let f5 := slice box 3 (flight5 (F k) (D k)).width
  let w j := receiverFieldSlice (T k) (D k) j s
  correctionProgram D sid external R A B k cap
    (f5.take (D k).outSeed.width) (f5.drop (D k).outSeed.width) (w 0) (w 5) (w 7)
    (s.take (SimQPT.receiverCore (F k) (T k) (D k)).width) f5 box

theorem receiver_correction_slice {P : Params} (D : Fields P) (f : P.Flight5) :
    slice (word (realReply P D) (some (.correction f))) 3 (flight5 P D).width = word (flight5 P D) f := by
  rw [← encodeMessage_correction]
  unfold encodeMessage tag
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change slice ([true,false,true] ++ word (flight5 P D) f ++ _) 3 _ = _
  rw [← length_word (flight5 P D) f,List.append_assoc]
  exact slice_append [true,false,true] (word (flight5 P D) f) _

theorem correctionOnWords_exact (k cap : ℕ) (d : Defaults (F k))
    (hd : R.fallback k = d.table) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (s : ReceiverRuntime.Memory (F k)) (q : ReceiverRuntime.Schedule (F k)) (f : (F k).Flight5)
    (box : Option (FS.Message (F k))) (h : receiverPlan q s = .correction f box) :
    correctionOnWords D sid external R A B k cap (word (schedule (F k) (D k)) q)
      (word (receiverMemory (F k) (T k) (D k)) s) =
    (fun (u : CorrectionResult (F k)) =>
      word (receiverResultCode (F k) (D k) (T k)) (u.1,⟨u.2,box⟩)) <$>
      lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
        pos cap (receiverCorrection d sid s.core f) := by
  obtain ⟨he,hb⟩ := receiverInput_correction q s f box h
  subst box
  simp only [correctionOnWords,receiverBoxSlice_exact,receiverInputWord_exact,he,receiver_correction_slice,
    receiver_core_take,receiverFieldSlice_exact]
  have htake : (word (flight5 (F k) (D k)) f).take (D k).outSeed.width = word (D k).outSeed f.1 := by
    rw [flight5,word_prod,← length_word (D k).outSeed f.1,List.take_left]
  have hdrop : (word (flight5 (F k) (D k)) f).drop (D k).outSeed.width = word (choice (F k)) f.2 := by
    rw [flight5,word_prod,← length_word (D k).outSeed f.1,List.drop_left]
  rw [htake,hdrop]
  exact correctionProgram_exact D sid external R A B k cap d hd pos hp s.core f _

variable {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
    {X : Type} {i : X ↪ List Bool} {k cap : X → ℕ} {q s : X → List Bool}

theorem correctionOnWords_ppt (w : FieldWidths F D T) (ws : WidthFields F T D H tail) (wa : LocalWidths F)
    (mv : MessageValidation F D)
    (hk : ComputableInPolyTime k i encUnary) (hcap : ComputableInPolyTime cap i encUnary)
    (hq : ComputableInPolyTime q i encBits) (hs : ComputableInPolyTime s i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => correctionOnWords D sid external R A B (k x) (cap x) (q x) (s x)) := by
  have hb := receiverInputWord_ppt ws hk hq (bitsDropWithInput hs ((receiverCoreWidth_ppt ws).comp hk))
  have hf := slice_lift hb (const 3) ((width_f5 ws).comp hk)
  have fields (j : Fin 8) := (receiverFieldSlice_ppt ws j).comp (hk.prod hs)
  have hw := w.outSeed.comp hk
  exact correctionProgram_ppt D sid external R A B w ws wa mv hk hcap
    (bitsTakeWithInput hf hw) (bitsDropWithInput hf hw) (fields 0) (fields 5) (fields 7)
    (bitsTakeWithInput hs ((receiverCoreWidth_ppt ws).comp hk)) hf hb

end QromOT.BatchOT.Global.SimQPTExplicit
