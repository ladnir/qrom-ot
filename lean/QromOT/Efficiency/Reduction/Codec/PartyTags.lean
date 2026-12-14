import QromOT.Efficiency.Reduction.Codec.SenderWords
import QromOT.Efficiency.Reduction.Codec.Slices

/-! Packed party requests for the corrupt-sender reduction. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase)
open HonestQPTFrame

variable {P : Params}

theorem senderChoiceRequest (D : Fields P) (x : P.Choice) :
    ∃ pad : Word, word (batchInput P D) (.choose x) =
      tagWord (1 : Fin 3) ++ word (choice P) x ++ pad := by
  unfold batchInput
  rw [word_transfer,word_tagged_single]
  exact ⟨_, rfl⟩

theorem senderSendRequest (D : Fields P) (x : P.Pairs) :
    ∃ tail : Word, word (batchInput P D) (.send x) = tagWord (0 : Fin 3) ++ tail := by
  unfold batchInput
  rw [word_transfer,word_tagged_single]
  exact ⟨_, List.append_assoc _ _ _⟩

theorem senderPollRequest (D : Fields P) :
    ∃ tail : Word, word (batchInput P D) .query = tagWord (2 : Fin 3) ++ tail := by
  unfold batchInput
  rw [word_transfer,word_tagged_single]
  exact ⟨_, List.append_assoc _ _ _⟩

theorem senderOptionSome {A : Type} (c : BitCode A) (x : A) :
    word (option c) (some x) = true :: word c x := by
  have hw := word_length (option c) (some x)
  rw [option_width] at hw
  unfold option at *
  rw [word_transfer,word_tagged_single] at hw ⊢
  rw [List.length_append,List.length_append,word_length,List.length_replicate] at hw
  have hp := Nat.add_left_cancel (show 1 + c.width + _ = 1 + c.width + 0 from hw)
  rw [hp]
  simp only [List.replicate_zero,List.append_nil]
  change tagWord (1 : Fin 2) ++ word c x = _
  have ht : tagWord (1 : Fin 2) = [true] := by decide
  rw [ht]
  exact List.singleton_append

theorem senderDonePhase (D : Fields P) (x : OTOutput P.Output) :
    ∃ pad : Word, word (receiverPhase P D) (.done x) =
      tagWord (3 : Fin 4) ++ (word (partyReply P D) (some x)).drop 1 ++ pad := by
  unfold receiverPhase
  rw [word_transfer,word_tagged_single]
  unfold partyReply
  rw [senderOptionSome]
  simp only [List.drop_succ_cons,List.drop_zero,word_transfer]
  refine ⟨?_, ?_⟩
  swap
  congr 2
  · apply congrArg (word (option (output P D)))
    cases x <;> rfl
  · rfl

theorem senderPhaseTag (D : Fields P) (p : FS.ReceiverPhase P) :
    ∃ tail : Word, word (receiverPhase P D) p =
      (match p with
       | .start => tagWord (0 : Fin 4)
       | .checking _ => tagWord (1 : Fin 4)
       | .waiting _ => tagWord (2 : Fin 4)
       | .done _ => tagWord (3 : Fin 4)) ++ tail := by
  unfold receiverPhase
  rw [word_transfer,word_tagged_single]
  cases p <;> exact ⟨_, List.append_assoc _ _ _⟩

end QromOT.BatchOT.Global.CertifiedFixedCodec
