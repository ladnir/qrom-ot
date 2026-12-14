import QromOT.Efficiency.Reduction.Codec.WarmSlots
import QromOT.Efficiency.Reduction.Codec.PartyTags

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame

variable {P : Params}

def warmFlightTag : Flight P → Fin 6
  | .f1 _ => 0
  | .f2 _ => 1
  | .f3 _ => 2
  | .f4 _ => 3
  | .f5 _ => 4
  | .f6 _ => 5

def warmFlightPayload (D : Fields P) : Flight P → Word
  | .f1 K => word (flight1Code P) K
  | .f2 h => word (SimQPT.digestCode P) h
  | .f3 ρ => word P.seedCode ρ
  | .f4 f => word (flight4 P D) f
  | .f5 f => word (flight5 P D) f
  | .f6 f => word (flight6 P D) f

theorem warmFlightWord (D : Fields P) (f : Flight P) :
    word (SimQPT.flight P D) f =
      tag (tagWord (warmFlightTag f)) (warmFlightPayload D f) (SimQPT.flight P D).width := by
  unfold SimQPT.flight
  rw [word_transfer,word_tagged_single]
  cases f <;> simp [tag,warmFlightTag,warmFlightPayload,word_length,BitCode.taggedBy_width,tagWord] <;> rfl

def warmFlightPack (D : Fields P) (j : Fin 6) (body : Word) : Word :=
  true :: tag (tagWord j) body (SimQPT.flight P D).width

theorem warmFlightPack_exact (D : Fields P) (f : Flight P) :
    warmFlightPack D (warmFlightTag f) (warmFlightPayload D f) =
      word (option (SimQPT.flight P D)) (some f) := by
  rw [senderOptionSome,warmFlightWord]
  rfl

def warmFlightHas (w : Word) (j : Fin 6) : Bool :=
  decide (w.take 4 = true :: tagWord j)

theorem warmFlightHas_exact (D : Fields P) (f : Option (Flight P)) (j : Fin 6) :
    warmFlightHas (word (option (SimQPT.flight P D)) f) j =
      (match f with | none => false | some m => decide (warmFlightTag m = j)) := by
  cases f with
  | none =>
    rw [warmFlightHas,word_option_none]
    have hw : 1 ≤ (option (SimQPT.flight P D)).width := by rw [option_width]; omega
    cases h : (option (SimQPT.flight P D)).width with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  | some m =>
    rw [← warmFlightPack_exact,warmFlightHas,warmFlightPack]
    have hw : (tagWord (warmFlightTag m)).length = 3 := rfl
    unfold tag
    simp only [List.take_succ_cons,List.cons.injEq,true_and,List.append_assoc]
    rw [← hw,List.take_append_of_le_length le_rfl,List.take_length]
    have inj : Function.Injective (tagWord (t := 6)) := by
      decide
    by_cases h : warmFlightTag m = j
    · simp [h]
    · have hn : tagWord (warmFlightTag m) ≠ tagWord j := fun q => h (inj q)
      simp [h,hn]

end QromOT.BatchOT.Global.CertifiedFixedCodec
