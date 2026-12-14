import QromOT.Efficiency.Reduction.Codec.WarmWords

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOTq.Passive (RPh SPh)
open HonestQPTFrame

variable {P : Params}

def warmRTag : RPh P → Fin 6
  | .start => 0
  | .wait2 => 1
  | .wait4 => 2
  | .wait6 => 3
  | .done _ => 4
  | .aborted => 5

def warmRBody (D : Fields P) : RPh P → Word
  | .done o => word (output P D) o
  | _ => []

theorem warmRPhase_word (D : Fields P) (r : RPh P) :
    word (rPhase P D) r = tag (tagWord (warmRTag r)) (warmRBody D r) (rPhase P D).width := by
  unfold rPhase
  rw [word_transfer,word_tagged_single]
  cases r <;> simp [tag,warmRTag,warmRBody,word_length,BitCode.taggedBy_width,tagWord] <;> rfl

def warmRPhasePack (D : Fields P) (j : Fin 6) (w : Word) : Word :=
  tag (tagWord j) w (rPhase P D).width

theorem warmRPhasePack_exact (D : Fields P) (r : RPh P) :
    warmRPhasePack D (warmRTag r) (warmRBody D r) = word (rPhase P D) r :=
  (warmRPhase_word D r).symm

theorem warmRPhaseTag (D : Fields P) (r : RPh P) :
    (word (rPhase P D) r).take 3 = tagWord (warmRTag r) := by
  rw [warmRPhase_word]
  unfold tag
  have h : (tagWord (warmRTag r)).length = 3 := rfl
  rw [← h,List.append_assoc,List.take_append_of_le_length le_rfl,List.take_length]

end QromOT.BatchOT.Global.CertifiedFixedCodec
