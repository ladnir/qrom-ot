import QromOT.Efficiency.Honest.FirstFlight

/-! First-flight state updates in the canonical local-state layout. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTField CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def firstResult (T : TapeFields P) (D : Fields P) (s : HonestQPTFrame.Word) (keys digest : HonestQPTFrame.Word) :
    HonestQPTFrame.Word × HonestQPTFrame.Word :=
  let msg := encodeMessage P D [false,false] keys
  let state := put s (fromReceiverOff T D) (realReply P D).width msg
  let phase := tag [true,false] digest (receiverPhase P D).width
  (msg,put state (phaseOff T D) (receiverPhase P D).width phase)

def PhaseFields (P : Params) : Fin 4 → Type := ![Unit, BitVec P.wb, P.Row → P.L, OTOutput P.Output]

def phaseCodec (D : Fields P) : (j : Fin 4) → BitCode (PhaseFields P j) :=
  let out := (option (output P D)).transfer (show OTOutput P.Output ≃ Option P.Output from
    { toFun := fun | .aborted => none | .delivered x => some x
      invFun := fun | none => .aborted | some x => .delivered x
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl })
  Fin.cases BitCode.unit (Fin.cases ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb))
    (Fin.cases (rows P P.labCode) (Fin.cases out (fun i => nomatch i))))

theorem checking_word (D : Fields P) (d : BitVec P.wb) :
    tag [true,false] (VecWord P.wb d) (receiverPhase P D).width =
      word (receiverPhase P D) (.checking d) := by
  change _ = word (BitCode.tagged (phaseCodec D)) ⟨(1 : Fin 4),d⟩
  rw [word_tagged (A := fun _ => phaseCodec D) 0 1 d]
  have hh : tagWord (1 : Fin 4) = [true,false] := by decide
  have hw : (receiverPhase P D).width = 2 + BitCode.supWidth (Equiv.refl _) (phaseCodec D) := rfl
  rw [hh,hw]
  have hz : (phaseCodec D 1).width = P.wb := rfl
  rw [hz]
  simp only [tag,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

private theorem put_append (w tail : HonestQPTFrame.Word) (off size : ℕ) (v : HonestQPTFrame.Word)
    (h : off + size ≤ w.length) :
    put (w ++ tail) off size v = put w off size v ++ tail := by
  simp only [put,List.take_append_of_le_length (show off ≤ w.length by omega),
    List.drop_append_of_le_length h,List.append_assoc]

private theorem senderFrame_end (T : TapeFields P) (D : Fields P) (s : ReceiverRealReads.Memory P) :
    fromReceiverOff T D + (realReply P D).width = (sendWord T D s).length := by
  simp [sendWord,fromReceiverOff,fromSenderOff,sentOff,replyOff,pairsOff,CertifiedPartyUniform.length_word]
  omega

theorem putInboxReceiver_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P)
    (o : Option (FS.Message P)) :
    put (word (localState P T D) s) (fromReceiverOff T D) (realReply P D).width
      (word (realReply P D) o) = word (localState P T D) { s with sender.fromReceiver := o } := by
  let tail := word (recvCoins P T D) s.r ++ word (option (choice P)) s.choice ++ word (receiverPhase P D) s.receiver
  have hx (st : ReceiverRealReads.Memory P) :
      word (localState P T D) {s with sender := st} = sendWord T D st ++ tail := by
    simp [localWord_exact,localWord,List.append_assoc,tail]
  change put (word (localState P T D) {s with sender := s.sender}) _ _ _ =
    word (localState P T D) {s with sender := {s.sender with fromReceiver := o}}
  rw [hx,hx,put_append _ _ _ _ _ (senderFrame_end T D s.sender).le,fromReceiver_put]

theorem putPhase_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P) (z : FS.ReceiverPhase P) :
    put (word (localState P T D) s) (phaseOff T D) (receiverPhase P D).width
      (word (receiverPhase P D) z) = word (localState P T D) {s with receiver := z} := by
  rw [localWord_exact,localWord_exact]
  let pre := sendWord T D s.sender ++ word (recvCoins P T D) s.r ++ word (option (choice P)) s.choice
  have hp : pre.length = phaseOff T D := by
    simp only [pre,phaseOff,choiceOff,recvTapeOff,List.length_append,← sendWord_exact _ _ s.sender,
      CertifiedPartyUniform.length_word]
  have h := put_exact pre (word (receiverPhase P D) s.receiver) (word (receiverPhase P D) z) []
  simpa only [hp,localWord,CertifiedPartyUniform.length_word, List.append_nil] using h

theorem firstResult_exact (T : TapeFields P) (D : Fields P) (s : OTReal.Local P)
    (K : P.Flight1) (d : BitVec P.wb) :
    firstResult T D (word (localState P T D) s) (word (flight1Code P) K) (VecWord P.wb d) =
      (word (realReply P D) (some (.keys K)),word (localState P T D)
        {s with receiver := .checking d,sender.fromReceiver := some (.keys K)}) := by
  simp only [firstResult,encodeMessage_keys,checking_word,putInboxReceiver_exact,putPhase_exact]

end QromOT.BatchOT.Global.HonestQPTFrame
