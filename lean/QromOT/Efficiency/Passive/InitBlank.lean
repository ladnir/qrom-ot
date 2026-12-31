import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Reduction.Codec.Defaults
import QromOT.Efficiency.Reduction.Codec.WarmFlight
import QromOT.Efficiency.Simulator.InitPassive
import QromOT.Efficiency.Reduction.Codec.Tapes
import QromOT.Efficiency.Simulator.InitAssemble
import QromOT.Efficiency.Simulator.Widths

/-! Uniform blank portions of the native simulator's initial states. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTInit

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open SimQPT
open HonestQPTFrame (FieldWidths realReply_width tag)
open HonestQPTState (TapeFields)
open CertifiedFixedCodec (word_option_none word_transfer)
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedPartyUniform
open private senderEquiv receiverEquiv from QromOT.Efficiency.Simulator.State

variable {P : Params}

theorem startSenderWord : word (senderStage P) .start = List.replicate (senderStage P).width false := by
  unfold senderStage
  rw [word_transfer,word_tagged_single]
  simp only [senderEquiv,Equiv.coe_fn_mk,Fin.cases_zero,BitCode.unit_width,Nat.sub_zero,
    BitCode.transfer_width,BitCode.taggedBy_width]
  have ht : tagWord (0 : Fin 4) = [false,false] := by decide
  have hw : BitCode.tagWidth 4 = 2 := rfl
  rw [ht,hw,List.replicate_add]
  rfl

theorem startReceiverWord (D : Fields P) :
    word (receiverStage P D) .wait1 = List.replicate (receiverStage P D).width false := by
  unfold receiverStage
  rw [word_transfer,word_tagged_single]
  simp only [receiverEquiv,Equiv.coe_fn_mk,Fin.cases_zero,BitCode.unit_width,Nat.sub_zero,
    BitCode.transfer_width,BitCode.taggedBy_width]
  have ht : tagWord (0 : Fin 4) = [false,false] := by decide
  have hw : BitCode.tagWidth 4 = 2 := rfl
  rw [ht,hw,List.replicate_add]
  rfl

theorem senderBlank_word (D : Fields P) :
    senderBlank D = List.replicate ((senderStage P).width + ((realReply P D).width + (realReply P D).width)) false := by
  unfold senderBlank
  simp only [CertifiedPartyUniform.word_prod,startSenderWord,realReply,word_option_none,← List.replicate_add]

theorem receiverBlank_word (D : Fields P) :
    receiverBlank D = List.replicate ((receiverStage P D).width + ((option (flight P D)).width +
      ((option (flight P D)).width + (option (packetCode P)).width)) + (realReply P D).width) false := by
  unfold receiverBlank
  simp only [CertifiedPartyUniform.word_prod,startReceiverWord,realReply,word_option_none,← List.replicate_add]

theorem mailBlank_word (D : Fields P) :
    word (mail P D) (none,none) = List.replicate ((realReply P D).width + (realReply P D).width) false := by
  unfold mail
  simp only [CertifiedPartyUniform.word_prod,realReply,word_option_none,← List.replicate_add]

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}

theorem senderBlank_ppt (w : WidthFields F T D H tail) :
    ComputableInPolyTime (fun k => senderBlank (D k)) encUnary encBits := by
  let r := width_option (width_message w)
  exact ((bitsReplicate false).comp (unary_add' (width_senderStage w) (unary_add' r r))).of_enc_eq
    (fun k => congrArg encBits (senderBlank_word (D k)))

theorem receiverBlank_ppt (w : WidthFields F T D H tail) :
    ComputableInPolyTime (fun k => receiverBlank (D k)) encUnary encBits := by
  let net := width_option (width_flight w)
  let sz := unary_add' (unary_add' (width_receiverStage w)
    (unary_add' net (unary_add' net (width_option (width_pkt w))))) (width_option (width_message w))
  exact ((bitsReplicate false).comp sz).of_enc_eq (fun k => congrArg encBits (receiverBlank_word (D k)))

theorem mailBlank_ppt (w : WidthFields F T D H tail) :
    ComputableInPolyTime (fun k => word (mail (F k) (D k)) (none,none)) encUnary encBits := by
  let r := width_option (width_message w)
  exact ((bitsReplicate false).comp (unary_add' r r)).of_enc_eq (fun k => congrArg encBits (mailBlank_word (D k)))

theorem passivePadding_ppt (w : WidthFields F T D H tail) :
    ComputableInPolyTime (fun k => List.replicate (passivePadding (T k) (D k) (tail k)) false) encUnary encBits :=
  let a := width_passiveFresh w
  let b := width_passiveActive w
  (bitsReplicate false).comp (unary_sub' (unary_max.comp (a.prod b)) a)

end QromOT.BatchOT.Global.PassiveQPTInit
