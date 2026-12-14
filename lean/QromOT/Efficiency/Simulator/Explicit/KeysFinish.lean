import QromOT.Efficiency.Simulator.Explicit.ReceiverHashes
import QromOT.Efficiency.Simulator.Receiver.ResultAssembly
import QromOT.Efficiency.Reduction.Codec.WarmFlight
import QromOT.Efficiency.Honest.Output

/-! # Exact receiver response programming and retained state fields -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTFrame (tag tag_ppt word_some encodeMessage encodeMessage_response)
open HonestQPTState (TapeFields)
open CertifiedFixedCodec (warmFlightPack warmFlightPack_exact warmFlightTag warmFlightPayload)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {P : Params}

theorem receiverWait5_word (D : Fields P) :
    word (receiverStage P D) .wait5 = tag [false,true] [] (receiverStage P D).width := by
  let Y : Fin 4 → Type := ![Unit,P.Flight1,Unit,P.Flight5]
  let B : (j : Fin 4) → BitCode (Y j) :=
    Fin.cases BitCode.unit (Fin.cases (flight1Code P)
      (Fin.cases BitCode.unit (Fin.cases (flight5 P D) (fun j => nomatch j))))
  change word (BitCode.tagged B) ⟨(2 : Fin 4),()⟩ = _
  rw [word_tagged_single,show tagWord (2 : Fin 4) = [false,true] by decide]
  have hw : (receiverStage P D).width = 2 + BitCode.supWidth (Equiv.refl _) B := rfl
  rw [hw]
  simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left,Nat.sub_zero]
  rfl

def receiverKeysFinishWord (D : Fields P) (core stable box seed f : List Bool) (ok : Bool) : List Bool :=
  if ok then
    let pkt := f.take (packetCode P).width
    let reply := encodeMessage P D [true,false] f
    reply ++ stable ++ tag [false,true] [] (receiverStage P D).width ++
      warmFlightPack D 3 f ++ warmFlightPack D 2 seed ++ (true :: pkt) ++ box
  else List.replicate (realReply P D).width false ++ core ++ box

theorem receiverKeysFinishWord_exact (D : Fields P) (T : TapeFields P)
    (s : ReceiverCore.Memory P) (K : P.Flight1) (ρ : P.Seed) (f : P.Flight4)
    (box : Option (FS.Message P)) (ok : Bool) :
    receiverKeysFinishWord D (word (SimQPT.receiverCore P T D) s) (receiverStableWord D T s)
      (word (realReply P D) box) (word P.seedCode ρ) (word (flight4 P D) f) ok =
      let u := keysResult s K ρ f ok
      word (receiverResultCode P D T) (u.1,⟨u.2,box⟩) := by
  rw [keys_result_layout D T]
  cases ok
  · rw [receiverKeysFinishWord,realReply,option_none_word]
    simp only [option_width, Bool.false_eq_true,ite_false]
  · simp only [receiverKeysFinishWord,ite_true,encodeMessage_response,← receiverWait5_word]
    have hpak : (word (flight4 P D) f).take (packetCode P).width = word (packetCode P) f.1 := by
      rw [flight4,word_prod,← length_word (packetCode P) f.1,List.take_left]
    rw [hpak,show warmFlightPack D 3 (word (flight4 P D) f) =
      word (option (flight P D)) (some (.f4 f)) from warmFlightPack_exact D (.f4 f)]
    rw [show warmFlightPack D 2 (word P.seedCode ρ) = word (option (flight P D)) (some (.f3 ρ))
      from warmFlightPack_exact D (.f3 ρ)]
    rw [word_some (packetCode P) f.1]
    simp only [tag,option_width,List.length_cons,List.length_nil,length_word,
      Nat.zero_add,Nat.add_sub_cancel_left,Nat.sub_self,List.replicate_zero,List.append_nil,List.cons_append,List.nil_append]

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {core stable box seed response : X → List Bool} {ok : X → Bool}

theorem receiverKeysFinishWord_ppt (w : WidthFields F T D H tail) (hk : ComputableInPolyTime k i encUnary)
    (hcore : ComputableInPolyTime core i encBits) (hst : ComputableInPolyTime stable i encBits)
    (hb : ComputableInPolyTime box i encBits) (hs : ComputableInPolyTime seed i encBits)
    (hr : ComputableInPolyTime response i encBits) (ho : ComputableInPolyTime ok i encBool) :
    ComputableInPolyTime (fun x =>
      receiverKeysFinishWord (D (k x)) (core x) (stable x) (box x) (seed x) (response x) (ok x)) i encBits := by
  have hreplyWidth := (width_option (width_message w)).comp hk
  have hnil := (bitsReplicate false).comp hreplyWidth
  have hp := bitsCons (const true) (bitsTakeWithInput hr ((width_pkt w).comp hk))
  have hrep := tag_ppt (const [true]) (tag_ppt (const [true,false]) hr ((width_message w).comp hk)) hreplyWidth
  have hphase := tag_ppt (const [false,true]) (const []) ((width_receiverStage w).comp hk)
  have hf4 := bitsCons (const true) (tag_ppt (const (tagWord (3 : Fin 6))) hr ((width_flight w).comp hk))
  have hf3 := bitsCons (const true) (tag_ppt (const (tagWord (2 : Fin 6))) hs ((width_flight w).comp hk))
  exact ho.ite (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend hrep hst)
    hphase) hf4) hf3) hp) hb) (bitsAppend (bitsAppend hnil hcore) hb)

end QromOT.BatchOT.Global.SimQPTExplicit
