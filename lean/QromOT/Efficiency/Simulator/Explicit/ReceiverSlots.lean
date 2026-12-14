import QromOT.Efficiency.Simulator.Explicit.ReceiverTags
import QromOT.Efficiency.Simulator.Widths

/-! # Exact receiver state slices used by schedule dispatch -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (slice slice_lift)
open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 800000

variable {P : Params} (T : TapeFields P) (D : Fields P)

def receiverStableWidth : ℕ :=
  (rows P P.labCode).width + (P.saltCode.width + ((receiverCoins P T).width +
    (P.outSaltCode.width + ((digestCode P).width + (output P D).width))))

theorem receiverStable_length (s : ReceiverCore.Memory P) :
    (receiverStableWord D T s).length = receiverStableWidth T D := by
  simp only [receiverStableWord,receiverStableWidth,List.length_append,length_word]
  omega

def receiverPhaseSlice (w : List Bool) : List Bool :=
  slice w (receiverStableWidth T D) (receiverStage P D).width

def receiverBoxSlice (w : List Bool) : List Bool :=
  w.drop (receiverCore P T D).width

theorem receiverPhaseSlice_exact (s : ReceiverRuntime.Memory P) :
    receiverPhaseSlice T D (word (receiverMemory P T D) s) = word (receiverStage P D) s.core.phase := by
  rw [receiver_memory_word D T,word_prod,receiver_core_layout]
  simp only [receiverPhaseSlice,slice,receiverControlWord,List.append_assoc,← receiverStable_length T D s.core,
    List.drop_left,← length_word (receiverStage P D) s.core.phase,List.take_left]

theorem receiverBoxSlice_exact (s : ReceiverRuntime.Memory P) :
    receiverBoxSlice T D (word (receiverMemory P T D) s) = word (realReply P D) s.inbox := by
  rw [receiver_memory_word D T,word_prod]
  change (word (receiverCore P T D) s.core ++ word (realReply P D) s.inbox).drop
    (receiverCore P T D).width = _
  rw [← length_word (receiverCore P T D) s.core,List.drop_left]

variable {F : ℕ → Params} {T' : ∀ k, TapeFields (F k)} {D' : ∀ k, Fields (F k)}
    {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}

theorem receiverStableWidth_ppt (w : WidthFields F T' D' H tail) :
    ComputableInPolyTime (fun k => receiverStableWidth (T' k) (D' k)) encUnary encUnary := by
  have coins : HasWidth (fun k => receiverCoins (F k) (T' k)) :=
    width_prod w.offset (width_prod w.offset (width_rows w.enc w.rows))
  exact unary_add' (width_rows w.label w.rows) (unary_add' w.salt
    (unary_add' coins (unary_add' w.outSalt (unary_add' w.digest (width_pi w.message w.outputs)))))

theorem receiverCoreWidth_ppt (w : WidthFields F T' D' H tail) :
    HasWidth (fun k => receiverCore (F k) (T' k) (D' k)) := by
  have h : ∀ k, (receiverCore (F k) (T' k) (D' k)).width =
      (receiverMemory (F k) (T' k) (D' k)).width - (realReply (F k) (D' k)).width := by
    intro k
    change _ = _ + _ - _
    exact (Nat.add_sub_cancel _ _).symm
  exact (unary_sub' (width_receiverMemory w) (width_option (width_message w))).of_enc_eq
    fun k => congrArg encUnary (h k)

variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {s : (a : X) → ReceiverRuntime.Memory (F (k a))}

theorem receiverPhase_ppt (w : WidthFields F T' D' H tail)
    (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime (fun a => word (receiverMemory (F (k a)) (T' (k a)) (D' (k a))) (s a))
      i encBits) :
    ComputableInPolyTime (fun a => phaseTag (s a).core.phase) i (encFinite (Fin 3)) :=
  (phaseWordTag_ppt.comp
    (slice_lift hs ((receiverStableWidth_ppt w).comp hk) ((width_receiverStage w).comp hk))).of_enc_eq
      fun a => congrArg (encFinite (Fin 3))
        ((congrArg phaseWordTag (receiverPhaseSlice_exact (T' (k a)) (D' (k a)) (s a))).trans
          (phaseWordTag_exact (D' (k a)) (s a).core.phase)).symm

theorem receiverInbox_ppt (w : WidthFields F T' D' H tail)
    (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime (fun a => word (receiverMemory (F (k a)) (T' (k a)) (D' (k a))) (s a))
      i encBits) :
    ComputableInPolyTime (fun a => (s a).inbox.elim 0 messageTag) i (encFinite (Fin 3)) :=
  by
    have hbox : ComputableInPolyTime
        (fun a => receiverBoxSlice (T' (k a)) (D' (k a))
          (word (receiverMemory (F (k a)) (T' (k a)) (D' (k a))) (s a))) i encBits :=
      bitsDropWithInput hs ((receiverCoreWidth_ppt w).comp hk)
    exact (inboxWordTag_ppt.comp hbox).of_enc_eq (g := fun a => (s a).inbox.elim 0 messageTag)
      fun a => congrArg (encFinite (Fin 3))
        ((inboxWordTag_exact (D' (k a)) (s a).inbox).symm.trans
          (congrArg inboxWordTag (receiverBoxSlice_exact (T' (k a)) (D' (k a)) (s a)).symm))
end QromOT.BatchOT.Global.SimQPTExplicit
