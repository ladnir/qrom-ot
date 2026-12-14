import EchoOT.BatchOT.Global.M6SimQPTExplicitKeysPPT
import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverInput

/-! # Compiled receiver keys activation from its normalized network and private state words -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6SimQPT M6PartyUniform
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTFirst M6HonestQPTState M6HonestQPTTags
open M6HonestQPTFrame (FieldWidths slice slice_lift slice_append encodeMessage_keys encodeMessage tag)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (d : ∀ k, Defaults (F k))

def receiverKeysOnWords (k cap : ℕ) (q s : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  let box := receiverInputWord (D k) q (receiverBoxSlice (T k) (D k) s)
  let f j := receiverFieldSlice (T k) (D k) j s
  receiverKeysProgram D sid external R A B I d k cap
    (slice box 3 (flight1Code (F k)).width) (f 0) (f 1) (f 2) (f 3) (f 4) (f 6)
    (s.take (M6SimQPT.receiverCore (F k) (T k) (D k)).width)
    (s.take (receiverStableWidth (T k) (D k))) box

theorem receiver_core_take {P : Params} (D : Fields P) (T : TapeFields P) (s : ReceiverRuntime.Memory P) :
    (word (receiverMemory P T D) s).take (M6SimQPT.receiverCore P T D).width =
    word (M6SimQPT.receiverCore P T D) s.core := by
  rw [receiver_memory_word,word_prod,← length_word (M6SimQPT.receiverCore P T D) s.core,List.take_left]

theorem receiver_stable_take {P : Params} (D : Fields P) (T : TapeFields P) (s : ReceiverRuntime.Memory P) :
    (word (receiverMemory P T D) s).take (receiverStableWidth T D) = receiverStableWord D T s.core := by
  rw [receiver_memory_word,word_prod,receiver_core_layout,List.append_assoc,← receiverStable_length,List.take_left]

theorem receiver_keys_slice {P : Params} (D : Fields P) (K : P.Flight1) :
    slice (word (realReply P D) (some (.keys K))) 3 (flight1Code P).width = word (flight1Code P) K := by
  rw [← encodeMessage_keys]
  unfold encodeMessage tag
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  change slice ([true,false,false] ++ word (flight1Code P) K ++ _) 3 _ = _
  rw [← length_word (flight1Code P) K,List.append_assoc]
  exact slice_append [true,false,false] (word (flight1Code P) K) _

theorem receiverKeysOnWords_exact (k cap : ℕ) [Nonempty (F k).Offset] (encS : ProbComp (F k).EncCoins)
    (hd : R.fallback k = (d k).table) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (s : ReceiverRuntime.Memory (F k)) (q : ReceiverRuntime.Schedule (F k)) (K : (F k).Flight1)
    (box : Option (FS.Message (F k))) (h : receiverPlan q s = .keys K box) :
    receiverKeysOnWords D sid external R A B I d k cap (word (schedule (F k) (D k)) q)
      (word (receiverMemory (F k) (T k) (D k)) s) =
    (fun (u : CorrectionResult (F k)) =>
      word (receiverResultCode (F k) (D k) (T k)) (u.1,⟨u.2,box⟩)) <$>
      lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
        pos cap (receiverKeys (d k) sid encS s.core K) := by
  obtain ⟨he,hb⟩ := receiverInput_keys q s K box h
  subst box
  simp only [receiverKeysOnWords,receiverBoxSlice_exact,receiverInputWord_exact,he,receiver_keys_slice,
    receiver_core_take,receiver_stable_take,receiverFieldSlice_exact]
  exact receiverKeysProgram_exact D sid external R A B I d k cap encS hd pos hp s.core K _

variable {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
    {X : Type} {i : X ↪ List Bool} {k cap : X → ℕ} {q s : X → List Bool}

theorem receiverKeysOnWords_ppt (w : FieldWidths F D T) (ws : WidthFields F T D H tail) (wa : LocalWidths F)
    (hv : HasValidation (fun j => (F j).seedCode))
    (hd : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits)
    (hk : ComputableInPolyTime k i encUnary) (hcap : ComputableInPolyTime cap i encUnary)
    (hq : ComputableInPolyTime q i encBits) (hs : ComputableInPolyTime s i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => receiverKeysOnWords D sid external R A B I d (k x) (cap x) (q x) (s x)) := by
  have hb := receiverInputWord_ppt ws hk hq (bitsDropWithInput hs ((receiverCoreWidth_ppt ws).comp hk))
  have hf (j : Fin 8) := (receiverFieldSlice_ppt ws j).comp (hk.prod hs)
  exact receiverKeysProgram_ppt D sid external R A B I d w ws wa hv hd hk hcap
    (slice_lift hb (const 3) ((width_f1 ws).comp hk)) (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) (hf 6)
    (bitsTakeWithInput hs ((receiverCoreWidth_ppt ws).comp hk))
    (bitsTakeWithInput hs ((receiverStableWidth_ppt ws).comp hk)) hb

end EchoOT.BatchOT.Global.M6SimQPTExplicit
