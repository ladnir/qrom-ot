import QromOT.Efficiency.Reduction.Codec.WarmNative
import QromOT.Efficiency.Reduction.Codec.WarmFlight
import QromOT.Efficiency.Honest.Output

/-! Extract the outer message from the actual warm reduction reply. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def noMessage (D : Fields P) : Word := List.replicate (realReply P D).width false

theorem noMessage_exact (D : Fields P) : noMessage D = word (realReply P D) none :=
  (word_option_none (message P D)).symm

def decodeWarm (D : Fields P) (w : Word) : Word :=
  if warmFlightHas w 0 then encodeMessage P D [false,false] (slice w 4 (flight1Code P).width)
  else if warmFlightHas w 3 then encodeMessage P D [true,false] (slice w 4 (flight4 P D).width)
  else if warmFlightHas w 4 then encodeMessage P D [false,true] (slice w 4 (flight5 P D).width)
  else if warmFlightHas w 5 then encodeMessage P D [true,true] (slice w 4 (flight6 P D).width)
  else noMessage D

private theorem warmBody (D : Fields P) (f : Flight P) :
    slice (word (option (SimQPT.flight P D)) (some f)) 4 (warmFlightPayload D f).length =
      warmFlightPayload D f := by
  rw [← warmFlightPack_exact,warmFlightPack]
  have h := slice_append ([true] ++ tagWord (warmFlightTag f)) (warmFlightPayload D f)
    (List.replicate ((SimQPT.flight P D).width - (tagWord (warmFlightTag f)).length -
      (warmFlightPayload D f).length) false)
  have hz : ([true] ++ tagWord (warmFlightTag f)).length = 4 := rfl
  rw [hz] at h
  simpa only [tag,List.append_assoc,List.cons_append,List.nil_append] using h

theorem decodeWarm_exact (D : Fields P) (f : Option (Flight P)) :
    decodeWarm D (word (option (SimQPT.flight P D)) f) =
      word (realReply P D) (f.bind FS.ReceiverExchange.decode) := by
  unfold decodeWarm
  simp only [warmFlightHas_exact]
  cases f with
  | none => simp [noMessage_exact]
  | some f =>
    cases f <;> simp [warmFlightTag,FS.ReceiverExchange.decode,noMessage_exact]
    · have h := warmBody D (.f1 ‹P.Flight1›)
      simp only [warmFlightPayload,CertifiedPartyUniform.length_word] at h
      rw [h,encodeMessage_keys]
    · have h := warmBody D (.f4 ‹P.Flight4›)
      simp only [warmFlightPayload,CertifiedPartyUniform.length_word] at h
      rw [h,encodeMessage_response]
    · have h := warmBody D (.f5 ‹P.Flight5›)
      simp only [warmFlightPayload,CertifiedPartyUniform.length_word] at h
      erw [h,encodeMessage_correction]
    · have h := warmBody D (.f6 ‹P.Flight6›)
      simp only [warmFlightPayload,CertifiedPartyUniform.length_word] at h
      erw [h,encodeMessage_payload]

end QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule
