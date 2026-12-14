import QromOT.Efficiency.Honest.PayloadFrame

/-! Full receiver-payload activation, including its final delivered state. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTPayload

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTReadWord HonestQPTField ReceiverHonestProgram HonestQPTDispatch
open HonestQPTFrame (FieldWidths recvSeedAt choiceAt labelAt payloadSaltAt payloadCipherAt
  recvSeedAt_exact choiceAt_exact labelAt_exact payloadSaltAt_exact payloadCipherAt_exact
  put putPhase_exact tag phaseCodec)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def deliverWord (P : Params) (D : Fields P) (out : Word) : Word :=
  tag [true,true] (tag [true] out (CertifiedNetworkCodecs.option (output P D)).width) (receiverPhase P D).width

theorem deliverWord_exact (P : Params) (D : Fields P) (out : P.Output) :
    deliverWord P D (word (output P D) out) = word (receiverPhase P D) (.done (.delivered out)) := by
  unfold deliverWord
  rw [← HonestQPTFrame.word_some]
  change _ = word (BitCode.tagged (phaseCodec D)) ⟨(3 : Fin 4),.delivered out⟩
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => phaseCodec D) 0 3 (.delivered out)]
  have ht : CertifiedPartyUniform.tagWord (3 : Fin 4) = [true,true] := by decide
  have hw : (receiverPhase P D).width = 2 + BitCode.supWidth (Equiv.refl _) (phaseCodec D) := rfl
  rw [ht,hw]
  have hz : (phaseCodec D 3).width = (option (output P D)).width := rfl
  rw [hz]
  simp only [tag,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

def receiverActivation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (s : Word) : FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  (fun out => (List.replicate (realReply (F k) (D k)).width false,
    put s (HonestQPTFrame.phaseOff (T k) (D k)) (receiverPhase (F k) (D k)).width
      (deliverWord (F k) (D k) out))) <$>
    receive sid R A B k (recvSeedAt (T k) (D k) s) (choiceAt (T k) (D k) s) (labelAt (T k) (D k) s)
      (payloadSaltAt (T k) (D k) s) (payloadCipherAt (T k) (D k) s)

theorem receiverActivation_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k limit : ℕ) (seed : (F k).Seed) (start : Bool) (s : OTReal.Local (F k))
    (lab : (F k).Row → (F k).L) (Y : (F k).Flight6) (σ : (F k).Choice)
    (hl : s.receiver = .waiting lab) (hy : s.sender.fromSender = some (.payload Y))
    (hc : s.choice = some σ) :
    receiverActivation sid R A B k (word (localState (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (localState (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit)
          (HonestQPTSeed.receiver seed (R.fallback k) start s) := by
  rw [receiverActivation,recvSeedAt_exact,choiceAt_exact _ _ _ _ hc,labelAt_exact _ _ _ _ hl,
    payloadSaltAt_exact _ _ _ _ hy,payloadCipherAt_exact _ _ _ _ hy,
    receive_exact sid R A B k limit s.r σ lab Y]
  have hf : recvFlight start s = .payload lab Y σ := by rw [recvFlight,hl,hy,hc]
  unfold HonestQPTSeed.receiver recvWith
  rw [hf]
  dsimp only
  have hd : OTReal.decodePayload (R.fallback k) s.r σ lab Y =
      some <$> readValue (R.fallback k) (outputReads s.r σ lab Y) (fun _ => ∅)
        (fun t => outVector k t s.r σ lab Y) := by
    simp [OTReal.decodePayload,readValue,map_bind,Receiver.output]
  rw [hd,bind_map_left,bind_pure_comp]
  simp only [ProbOracleComp.simulate_map,Functor.map_map,Option.elim_some]
  congr 1
  funext out
  simp only [deliverWord_exact,putPhase_exact,CertifiedPartyUniform.option_none_word,realReply,option_width]

end QromOT.BatchOT.Global.HonestQPTPayload
