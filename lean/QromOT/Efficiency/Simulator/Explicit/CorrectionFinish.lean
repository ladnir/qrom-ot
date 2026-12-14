import QromOT.Efficiency.Simulator.Explicit.CorrectionRequests
import QromOT.Efficiency.Simulator.Explicit.KeysFinish

/-! # Exact correction state updates and returned payload packing -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTFrame (tag tag_ppt encodeMessage encodeMessage_payload)
open HonestQPTState (TapeFields)
open CertifiedFixedCodec (warmFlightPack warmFlightPack_exact)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def receiverReplyOffset (T : TapeFields P) (D : Fields P) : ℕ :=
  receiverStableWidth T D + (receiverStage P D).width + (option (flight P D)).width

def correctionFinish (T : TapeFields P) (D : Fields P) (core f5 box payload : List Bool) (ready : Bool) :
    List Bool :=
  let incoming := warmFlightPack D 4 f5
  let tail := core.drop (receiverReplyOffset T D + (option (flight P D)).width)
  if ready then
    encodeMessage P D [true,true] payload ++ core.take (receiverStableWidth T D) ++
      tag [true,true] f5 (receiverStage P D).width ++ warmFlightPack D 5 payload ++ incoming ++ tail ++ box
  else
    List.replicate (realReply P D).width false ++ core.take (receiverReplyOffset T D) ++ incoming ++ tail ++ box

theorem receiverDone_word (D : Fields P) (f : P.Flight5) :
    word (receiverStage P D) (.done f) = tag [true,true] (word (flight5 P D) f) (receiverStage P D).width := by
  let Y : Fin 4 → Type := ![Unit,P.Flight1,Unit,P.Flight5]
  let B : (j : Fin 4) → BitCode (Y j) :=
    Fin.cases BitCode.unit (Fin.cases (flight1Code P)
      (Fin.cases BitCode.unit (Fin.cases (flight5 P D) (fun j => nomatch j))))
  change word (BitCode.tagged B) ⟨(3 : Fin 4),f⟩ = _
  rw [word_tagged_single,show tagWord (3 : Fin 4) = [true,true] by decide]
  have hw : (receiverStage P D).width = 2 + BitCode.supWidth (Equiv.refl _) B := rfl
  rw [hw]
  simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left,length_word]
  rfl

theorem correctionCore_slices (D : Fields P) (T : TapeFields P) (m : ReceiverCore.Memory P) :
    let core := word (SimQPT.receiverCore P T D) m
    core.take (receiverStableWidth T D) = receiverStableWord D T m ∧
    core.take (receiverReplyOffset T D) = receiverStableWord D T m ++
      word (receiverStage P D) m.phase ++ word (option (flight P D)) m.out ∧
    core.drop (receiverReplyOffset T D + (option (flight P D)).width) =
      word (option (packetCode P)) m.programmed := by
  dsimp only
  rw [receiver_core_layout]
  have h₀ := receiverStable_length T D m
  let a := receiverStableWord D T m ++ word (receiverStage P D) m.phase ++ word (option (flight P D)) m.out
  let b := word (option (flight P D)) m.rOut
  let c := word (option (packetCode P)) m.programmed
  have ha : a.length = receiverReplyOffset T D := by
    simp only [a,receiverReplyOffset,List.length_append,h₀,length_word]
  have hb : b.length = (option (flight P D)).width := length_word _ _
  refine ⟨?_,?_,?_⟩
  · rw [← h₀,List.take_left]
  · have he : receiverStableWord D T m ++ receiverControlWord D m = a ++ (b ++ c) := by
      simp only [a,b,c,receiverControlWord,List.append_assoc]
    rw [he,← ha,List.take_left]
  · have he : receiverStableWord D T m ++ receiverControlWord D m = (a ++ b) ++ c := by
      simp only [a,b,c,receiverControlWord,List.append_assoc]
    rw [he,← ha,← hb,← List.length_append,List.drop_left]

theorem correctionFinish_quiet_exact (D : Fields P) (T : TapeFields P)
    (s : ReceiverCore.Memory P) (f : P.Flight5) (box : Option (FS.Message P)) (ignored : List Bool) :
    correctionFinish T D (word (SimQPT.receiverCore P T D) s) (word (flight5 P D) f)
      (word (realReply P D) box) ignored false =
      let u := correctionQuiet s f
      word (receiverResultCode P D T) (u.1,⟨u.2,box⟩) := by
  obtain ⟨_,hp,ht⟩ := correctionCore_slices D T s
  simp only [correctionFinish,Bool.false_eq_true,ite_false,hp,ht,correctionQuiet,receiver_result_layout,
    receiverStableWord,receiverControlWord,List.append_assoc]
  rw [show warmFlightPack D 4 (word (flight5 P D) f) = word (option (flight P D)) (some (.f5 f))
    from warmFlightPack_exact D (.f5 f)]
  rw [show word (realReply P D) none = List.replicate (realReply P D).width false by
    rw [realReply,option_none_word,option_width]]

theorem correctionFinish_active_exact (D : Fields P) (T : TapeFields P)
    (s : ReceiverCore.Memory P) (f : P.Flight5) (box : Option (FS.Message P)) (Y : P.Flight6) :
    correctionFinish T D (word (SimQPT.receiverCore P T D) s) (word (flight5 P D) f)
      (word (realReply P D) box) (word (flight6 P D) Y) true =
    word (receiverResultCode P D T) (some (.payload Y),
      ⟨{s with phase := .done f,out := some (.f6 Y),rOut := some (.f5 f)},box⟩) := by
  obtain ⟨hs,_,ht⟩ := correctionCore_slices D T s
  simp only [correctionFinish,ite_true,hs,ht,receiver_result_layout,receiverStableWord,receiverControlWord,
    encodeMessage_payload,← receiverDone_word,List.append_assoc]
  rw [show warmFlightPack D 4 (word (flight5 P D) f) = word (option (flight P D)) (some (.f5 f))
    from warmFlightPack_exact D (.f5 f),
    show warmFlightPack D 5 (word (flight6 P D) Y) = word (option (flight P D)) (some (.f6 Y))
      from warmFlightPack_exact D (.f6 Y)]

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {core f5 box payload : X → List Bool} {ready : X → Bool}

theorem correctionFinish_ppt (w : WidthFields F T D H tail) (hk : ComputableInPolyTime k i encUnary)
    (hc : ComputableInPolyTime core i encBits) (hf : ComputableInPolyTime f5 i encBits)
    (hb : ComputableInPolyTime box i encBits) (hy : ComputableInPolyTime payload i encBits)
    (hr : ComputableInPolyTime ready i encBool) :
    ComputableInPolyTime (fun x => correctionFinish (T (k x)) (D (k x))
      (core x) (f5 x) (box x) (payload x) (ready x)) i encBits := by
  have hs := (receiverStableWidth_ppt w).comp hk
  have hphase := (width_receiverStage w).comp hk
  have hnet := (width_option (width_flight w)).comp hk
  have hoff := unary_add' (unary_add' hs hphase) hnet
  have ht := bitsDropWithInput hc (unary_add' hoff hnet)
  have hin := bitsCons (const true) (tag_ppt (const (tagWord (4 : Fin 6))) hf ((width_flight w).comp hk))
  have hO := bitsCons (const true) (tag_ppt (const (tagWord (5 : Fin 6))) hy ((width_flight w).comp hk))
  have hdone := tag_ppt (const [true,true]) hf hphase
  have hresp := (width_option (width_message w)).comp hk
  have hR := tag_ppt (const [true]) (tag_ppt (const [true,true]) hy ((width_message w).comp hk)) hresp
  have hnone := (bitsReplicate false).comp hresp
  exact hr.ite (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend hR
      (bitsTakeWithInput hc hs)) hdone) hO) hin) ht) hb)
    (bitsAppend (bitsAppend (bitsAppend (bitsAppend hnone (bitsTakeWithInput hc hoff)) hin) ht) hb)

end QromOT.BatchOT.Global.SimQPTExplicit
