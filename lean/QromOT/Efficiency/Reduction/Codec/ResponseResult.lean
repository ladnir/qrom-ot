import QromOT.Efficiency.Reduction.Codec.PayloadStep
import QromOT.Efficiency.Reduction.Codec.HashReads
import QromOT.Efficiency.Reduction.Codec.TagVector
import QromOT.Efficiency.Reduction.Codec.LabelVector

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields receiverPhase rows)
open HonestQPTFrame
open HonestQPTField (VecWord)

variable {P : Params}

def abortWord (P : Params) (D : Fields P) : Word :=
  tag [true,true] (List.replicate (option (output P D)).width false) (receiverPhase P D).width

theorem abortWord_exact (D : Fields P) :
    abortWord P D = word (receiverPhase P D) (.done .aborted) := by
  change _ = word (BitCode.tagged (phaseCodec D)) ⟨(3 : Fin 4),.aborted⟩
  rw [word_tagged_single (phaseCodec D) 3 .aborted]
  have h : (phaseCodec D 3).width = (option (output P D)).width := rfl
  have hw : (receiverPhase P D).width = 2 + BitCode.supWidth (Equiv.refl _) (phaseCodec D) := rfl
  have hb : word (phaseCodec D 3) .aborted = List.replicate (option (output P D)).width false :=
    word_option_none _
  simp only [abortWord,tag,h,hw,hb,List.length_cons,List.length_nil,Nat.zero_add,
    Nat.add_sub_cancel_left,List.length_replicate,show tagWord (3 : Fin 4) = [true,true] from by decide]

def senderResponseResult (T : TapeFields P) (D : Fields P) (st lab outSeed correction : Word) (ok : Bool) :
    Word × Word :=
  if ok then
    let msg := encodeMessage P D [false,true] (outSeed ++ correction)
    let state := put st (senderOutOffset T D) (realReply P D).width msg
    (msg,put state (senderPhaseOffset T D) (receiverPhase P D).width
      (tag [false,true] lab (receiverPhase P D).width))
  else
    (List.replicate (realReply P D).width false,
      put st (senderPhaseOffset T D) (receiverPhase P D).width (abortWord P D))

theorem senderResponseResult_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) (lab : P.Row → P.L)
    (u : P.Flight5) (ok : Bool) :
    senderResponseResult T D (word (senderPrefix P T D) (d,m))
      (word (rows P P.labCode) lab) (word D.outSeed u.1) (word (choice P) u.2) ok =
      if ok then
        (word (realReply P D) (some (.correction u)),word (senderPrefix P T D)
          (d,{m with phase := .waiting lab,fromReceiver := some (.correction u)}))
      else
        (word (realReply P D) none,word (senderPrefix P T D) (d,{m with phase := .done .aborted})) := by
  have hu : word D.outSeed u.1 ++ word (choice P) u.2 = word (flight5 P D) u :=
    (CertifiedPartyUniform.word_prod D.outSeed (choice P) u).symm
  cases ok
  · simp only [senderResponseResult,Bool.false_eq_true,ite_false,abortWord_exact,senderPutPhase_exact,
      realReply,word_option_none]
  · simp only [senderResponseResult,ite_true,hu,encodeMessage_correction,waiting_word,
      senderPutOut_exact,senderPutPhase_exact]

end QromOT.BatchOT.Global.CertifiedFixedCodec
