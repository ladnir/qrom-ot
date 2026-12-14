import QromOT.Efficiency.Simulator.Explicit.ReceiverFields
import QromOT.Efficiency.Simulator.Explicit.ReceiverDispatch
import QromOT.Efficiency.Honest.ScheduleWord
import QromOT.Efficiency.Reduction.Codec.PartyTags

/-! # Select the exact mailbox message from a normalized schedule and state -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT
open HonestQPTSchedule
open HonestQPTFrame (FieldWidths slice_lift)
open HonestQPTState (TapeFields)
open CertifiedPartyUniform (option_none_word)
open CertifiedFixedCodec (senderOptionSome)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def receiverInputMessage (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    Option (FS.Message P) :=
  match q with
  | .deliver j => if j = 0 then s.inbox else none
  | .inject j m => if j = 1 then some m else none
  | .read _ => none

theorem receiverInput_keys (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P)
    (K : P.Flight1) (box : Option (FS.Message P)) (h : receiverPlan q s = .keys K box) :
    receiverInputMessage q s = some (.keys K) ∧ box = some (.keys K) := by
  have h' : ∀ m b, receiverMessagePlan s.core m (some m) = ReceiverPlan.keys K b →
      some m = some (FS.Message.keys K) ∧ b = some (FS.Message.keys K) := by
    intro m b hm
    cases hp : s.core.phase <;> cases m <;> simp [receiverMessagePlan,hp] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact ⟨rfl,rfl⟩
  cases q with
  | read j => cases h
  | deliver j =>
    by_cases hj : j = 0
    · cases he : s.inbox with
      | none => simp [receiverPlan,hj,he] at h
      | some m =>
        have ha := h' m box (by simpa only [receiverPlan,hj,he,ite_true] using h)
        simpa only [receiverInputMessage,hj,he,ite_true] using ha
    · simp [receiverPlan,hj] at h
  | inject j m =>
    by_cases hj : j = 1
    · simpa only [receiverInputMessage,hj,ite_true] using
        h' m box (by simpa only [receiverPlan,hj,ite_true] using h)
    · simp [receiverPlan,hj] at h

theorem receiverInput_correction (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P)
    (f : P.Flight5) (box : Option (FS.Message P)) (h : receiverPlan q s = .correction f box) :
    receiverInputMessage q s = some (.correction f) ∧ box = some (.correction f) := by
  have h' : ∀ m b, receiverMessagePlan s.core m (some m) = ReceiverPlan.correction f b →
      some m = some (FS.Message.correction f) ∧ b = some (FS.Message.correction f) := by
    intro m b hm
    cases hp : s.core.phase <;> cases m <;> simp [receiverMessagePlan,hp] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact ⟨rfl,rfl⟩
  cases q with
  | read j => cases h
  | deliver j =>
    by_cases hj : j = 0
    · cases he : s.inbox with
      | none => simp [receiverPlan,hj,he] at h
      | some m =>
        have ha := h' m box (by simpa only [receiverPlan,hj,he,ite_true] using h)
        simpa only [receiverInputMessage,hj,he,ite_true] using ha
    · simp [receiverPlan,hj] at h
  | inject j m =>
    by_cases hj : j = 1
    · simpa only [receiverInputMessage,hj,ite_true] using
        h' m box (by simpa only [receiverPlan,hj,ite_true] using h)
    · simp [receiverPlan,hj] at h

def receiverInputWord (D : Fields P) (q inbox : List Bool) : List Bool :=
  if header q = [false,false] && !party q then inbox
  else if header q = [true,false] && party q then true :: contents D q
  else List.replicate (realReply P D).width false

theorem receiverInputWord_exact (D : Fields P) (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    receiverInputWord D (word (schedule P D) q) (word (realReply P D) s.inbox) =
      word (realReply P D) (receiverInputMessage q s) := by
  have hm : word (realReply P D) none = List.replicate (realReply P D).width false := by
    rw [realReply,option_none_word,option_width]
  cases q with
  | read i =>
    obtain ⟨hh,hp⟩ := read_exact D i
    simp [receiverInputWord,receiverInputMessage,hh,hm]
  | deliver i =>
    obtain ⟨hh,hp⟩ := deliver_exact D i
    rcases fin_two_cases i with rfl | rfl <;> simp [receiverInputWord,receiverInputMessage,hh,hp,hm]
  | inject i m =>
    obtain ⟨hh,hp,he⟩ := inject_exact D i m
    have hsome : word (realReply P D) (some m) = true :: word (message P D) m := by
      exact senderOptionSome (message P D) m
    rcases fin_two_cases i with rfl | rfl <;> simp [receiverInputWord,receiverInputMessage,hh,hp,he,hm,hsome]

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {q box : X → List Bool}

theorem receiverInputWord_ppt (w : WidthFields F T D H tl)
    (hk : ComputableInPolyTime k i encUnary) (hq : ComputableInPolyTime q i encBits)
    (hb : ComputableInPolyTime box i encBits) :
    ComputableInPolyTime (fun x => receiverInputWord (D (k x)) (q x) (box x)) i encBits := by
  have hc : ComputableInPolyTime (fun x => header (q x)) i encBits := bitsTakeWithInput hq (const 2)
  have hp : ComputableInPolyTime (fun x => party (q x)) i encBool :=
    (headD false).comp (bitsDropWithInput hq (const 2))
  have hmsg := bitsCons (const true) (slice_lift hq (const 3) ((width_message w).comp hk))
  have hnone := (bitsReplicate false).comp ((CertifiedPartyUniform.width_option (width_message w)).comp hk)
  exact ((decide_eq' hc (const [false,false])).bool_and' (bool_not.comp hp)).ite hb
    (((decide_eq' hc (const [true,false])).bool_and' hp).ite hmsg hnone)

end QromOT.BatchOT.Global.SimQPTExplicit
