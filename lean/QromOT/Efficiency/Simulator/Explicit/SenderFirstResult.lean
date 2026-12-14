import QromOT.Efficiency.Simulator.Explicit.SenderFirstStage
import QromOT.Efficiency.Honest.Output
import QromOT.Efficiency.Reduction.Codec.ScheduleResult

/-! # Word construction for the sender simulator's first-flight state update -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact SimQPT CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTFrame HonestQPTState CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

theorem checking_stage_word (h : BitVec P.wb) :
    word (senderStage P) (.checking h) =
      tag [true,false] (word (digestCode P) h) (senderStage P).width := by
  let sf : Fin 4 → Type := ![Unit,BitVec P.wb,Sender.SimFin P,Unit]
  let sc : (j : Fin 4) → BitCode (sf j) := Fin.cases BitCode.unit
    (Fin.cases (digestCode P) (Fin.cases (simFin P) (Fin.cases BitCode.unit (fun j => nomatch j))))
  change word (BitCode.tagged sc) ⟨(1 : Fin 4),h⟩ = _
  rw [word_tagged (A := fun _ => sc) 0 1 h]
  have hh : tagWord (1 : Fin 4) = [true,false] := by decide
  have hw : (senderStage P).width = 2 + BitCode.supWidth (Equiv.refl _) sc := rfl
  have hz : (sc 1).width = P.wb := rfl
  rw [hh,hw,hz]
  simp only [tag,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl
theorem sender_first_result_layout (D : Fields P) (T : TapeFields P)
    (s : SenderRuntime.Memory P) (h : BitVec P.wb) :
    word ((realReply P D).prod (SimQPT.senderMemory P T D)) (senderFirstResult s h) =
      let out := encodeMessage P D [false,false] (word (flight1Code P) (firstFlight s.n))
      out ++ word (nonce P) s.n ++ word (keyTape P T) s.k ++
        tag [true,false] (word (digestCode P) h) (senderStage P).width ++
        word (realReply P D) s.fromSender ++ out := by
  unfold senderFirstResult
  rw [word_prod]
  simp only [SimQPT.senderMemory,CertifiedFixedCodec.word_transfer,Equiv.coe_fn_mk,word_prod,
    checking_stage_word,encodeMessage_keys,List.append_assoc]

theorem sender_first_result_ppt {X : Type} {i : X ↪ List Bool} {P : X → Params}
    (D : (a : X) → Fields (P a)) (T : (a : X) → TapeFields (P a))
    (s : (a : X) → SenderRuntime.Memory (P a)) (h : (a : X) → BitVec (P a).wb)
    (keys : ComputableInPolyTime (fun a => word (flight1Code (P a)) (firstFlight (s a).n)) i encBits)
    (n : ComputableInPolyTime (fun a => word (nonce (P a)) (s a).n) i encBits)
    (key : ComputableInPolyTime (fun a => word (keyTape (P a) (T a)) (s a).k) i encBits)
    (digest : ComputableInPolyTime (fun a => word (digestCode (P a)) (h a)) i encBits)
    (ws : ComputableInPolyTime (fun a => (senderStage (P a)).width) i encUnary)
    (wr : ComputableInPolyTime (fun a => (message (P a) (D a)).width) i encUnary)
    (wo : ComputableInPolyTime (fun a => (realReply (P a) (D a)).width) i encUnary)
    (inbox : ComputableInPolyTime (fun a => word (realReply (P a) (D a)) (s a).fromSender) i encBits) :
    ComputableInPolyTime (fun a =>
      word ((realReply (P a) (D a)).prod (SimQPT.senderMemory (P a) (T a) (D a)))
        (senderFirstResult (s a) (h a))) i encBits := by
  have hout := tag_ppt (const [true]) (tag_ppt (const [false,false]) keys wr) wo
  have hs := tag_ppt (const [true,false]) digest ws
  exact (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend hout n) key) hs) inbox) hout).of_enc_eq
    fun a => congrArg encBits (sender_first_result_layout (D a) (T a) (s a) (h a))

end QromOT.BatchOT.Global.SimQPTExplicit
