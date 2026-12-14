import QromOT.Efficiency.Honest.CheckFrame

/-! Commit a receiver confirmation to abort or the packed correction flight. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField HonestQPTReadWord
open HonestQPTPayload (outAgg outAgg_exact outAgg_lift choiceBit choiceBit_exact choiceBit_lift)
open HonestQPTFrame hiding Word
open HonestQPTFirst (LocalWidths recvTapeAt recvTapeAt_exact)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def correction (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (seed choice labels : Word) : Word :=
  seed ++ ((List.range (F k).n).map (fun j => correctionBit A k (choiceBit choice j)
    (outAgg A B k j seed labels))).flatten

theorem correction_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (r : RecvCoins (F k)) (σ : (F k).Choice) (lab : (F k).Row → (F k).L) :
    correction A B k (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) lab) =
      word (flight5 (F k) (D k)) (r.ab,fun j => σ j + (F k).π (mix ((F k).outRow r.ab j) lab)) := by
  unfold correction
  rw [HonestQPTSender.range_map,CertifiedPartyUniform.word_prod]
  change _ = _ ++ word (zmod2Code.pi (F k).n) _
  rw [SimQPT.packed_vector zmod2Code (fun j => σ j + (F k).π (mix ((F k).outRow r.ab j) lab))]
  congr 2
  apply List.map_congr_left
  intro j _
  rw [choiceBit_exact,outAgg_exact,correctionBit_exact]

theorem correction_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {seed choice labels : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime seed input encBits)
    (hc : ComputableInPolyTime choice input encBits) (hl : ComputableInPolyTime labels input encBits) :
    ComputableInPolyTime (fun a => correction A B (k a) (seed a) (choice a) (labels a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  exact bitsAppend hs (bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun a i => correctionBit A (k a) (choiceBit (choice a) i) (outAgg A B (k a) i (seed a) (labels a)))
    (correctionBit_lift A (hk.comp p) (choiceBit_lift (hc.comp p) j)
      (outAgg_lift A B w (hk.comp p) j (hs.comp p) (hl.comp p)))))

def abortedWord (P : Params) (D : Fields P) : Word :=
  tag [true,true] (tag [false] [] (option (output P D)).width) (receiverPhase P D).width

theorem abortedWord_exact (P : Params) (D : Fields P) :
    abortedWord P D = word (receiverPhase P D) (.done .aborted) := by
  unfold abortedWord
  rw [← HonestQPTFrame.word_none]
  change _ = word (BitCode.tagged (phaseCodec D)) ⟨(3 : Fin 4),.aborted⟩
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => phaseCodec D) 0 3 (.aborted)]
  have ht : CertifiedPartyUniform.tagWord (3 : Fin 4) = [true,true] := by decide
  have hw : (receiverPhase P D).width = 2 + BitCode.supWidth (Equiv.refl _) (phaseCodec D) := rfl
  rw [ht,hw]
  have hz : (phaseCodec D 3).width = (option (output P D)).width := rfl
  rw [hz]
  simp only [tag,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

def confirmResult (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (state result : Word) : Word × Word :=
  if result.headD false then
    let lab := result.drop 1
    let msg := encodeMessage (F k) (D k) [false,true]
      (correction A B k (recvSeedAt (T k) (D k) state) (choiceAt (T k) (D k) state) lab)
    let waiting := tag [false,true] lab (receiverPhase (F k) (D k)).width
    (msg,put (put state (fromReceiverOff (T k) (D k)) (realReply (F k) (D k)).width msg)
      (phaseOff (T k) (D k)) (receiverPhase (F k) (D k)).width waiting)
  else (List.replicate (realReply (F k) (D k)).width false,
    put state (phaseOff (T k) (D k)) (receiverPhase (F k) (D k)).width (abortedWord (F k) (D k)))

theorem confirmResult_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (s : OTReal.Local (F k))
    (σ : (F k).Choice) (hc : s.choice = some σ) (result : Option ((F k).Row → (F k).L)) :
    confirmResult A B k (word (localState (F k) (T k) (D k)) s) (packCheck (F k) result) =
      let out := (Receiver.flight5 s.r σ result).map FS.Message.correction
      let u := match result with
        | none => {s with receiver := .done .aborted}
        | some lab => {s with receiver := .waiting lab,sender.fromReceiver := out}
      (word (realReply (F k) (D k)) out,word (localState (F k) (T k) (D k)) u) := by
  cases result with
  | none =>
    simp only [confirmResult,packCheck,List.headD_cons,Bool.false_eq_true,ite_false,abortedWord_exact,putPhase_exact]
    congr 1
    change List.replicate (realReply (F k) (D k)).width false = word (option (message (F k) (D k))) none
    rw [realReply, option_width]
    exact (CertifiedPartyUniform.option_none_word (message (F k) (D k))).symm
  | some lab =>
    simp only [confirmResult,packCheck,List.headD_cons,ite_true,List.drop_succ_cons,List.drop_zero]
    rw [recvSeedAt_exact,choiceAt_exact _ _ _ _ hc,correction_exact,encodeMessage_correction,waiting_word,
      putInboxReceiver_exact,putPhase_exact]
    rfl

end QromOT.BatchOT.Global.HonestQPTTags
