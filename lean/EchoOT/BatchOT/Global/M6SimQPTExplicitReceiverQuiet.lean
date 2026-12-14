import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverRetag
import EchoOT.BatchOT.Global.M6SimQPTExplicitCorrectionFinish
import EchoOT.BatchOT.Global.M6SimQPTExplicitKeysActive

/-! # Uniform execution of every quiet receiver activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6SimQPT M6PartyUniform
open M6HonestQPTState (TapeFields)
open M6HonestQPTFrame (slice slice_lift slice_append)
open M6HonestQPTSchedule
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} (D : Fields P) (T : TapeFields P)

def receiverReadMailbox (s : List Bool) : List Bool :=
  flightToMailbox D (slice s (receiverStableWidth T D + (receiverStage P D).width) (option (flight P D)).width)

theorem receiverReadMailbox_exact (s : ReceiverRuntime.Memory P) :
    receiverReadMailbox D T (word (receiverMemory P T D) s) =
      word (realReply P D) (s.core.out.bind FS.ReceiverExchange.decode) := by
  have h : (receiverStableWord D T s.core ++ word (receiverStage P D) s.core.phase).length =
      receiverStableWidth T D + (receiverStage P D).width := by
    rw [List.length_append,receiverStable_length,length_word]
  unfold receiverReadMailbox
  rw [receiver_memory_word D T,word_prod,receiver_core_layout]
  unfold receiverControlWord
  rw [← h,← length_word (option (flight P D)) s.core.out]
  have he := slice_append (receiverStableWord D T s.core ++ word (receiverStage P D) s.core.phase)
    (word (option (flight P D)) s.core.out)
    (word (option (flight P D)) s.core.rOut ++
      word (option (packetCode P)) s.core.programmed ++ word (realReply P D) s.inbox)
  rw [show _ = _ from (by simpa only [List.append_assoc] using he :
    slice ((receiverStableWord D T s.core ++
      (word (receiverStage P D) s.core.phase ++ word (option (flight P D)) s.core.out ++
        word (option (flight P D)) s.core.rOut ++ word (option (packetCode P)) s.core.programmed)) ++
      word (realReply P D) s.inbox)
      (receiverStableWord D T s.core ++ word (receiverStage P D) s.core.phase).length
      (word (option (flight P D)) s.core.out).length = _)]
  exact flightToMailbox_exact D _

def receiverQuietUpdate (s msg : List Bool) : List Bool :=
  let off := receiverReplyOffset T D
  let width := (option (flight P D)).width
  let core := s.take (M6SimQPT.receiverCore P T D).width
  s.take off ++ mailboxToFlight D msg ++ core.drop (off+width) ++ msg

theorem receiverQuietUpdate_exact (s : ReceiverRuntime.Memory P) (m : FS.Message P) :
    receiverQuietUpdate D T (word (receiverMemory P T D) s) (word (realReply P D) (some m)) =
      word (receiverMemory P T D) ⟨{s.core with rOut := some (FS.ReceiverExchange.encode m)},some m⟩ := by
  unfold receiverQuietUpdate
  obtain ⟨_,hp,ht⟩ := correctionCore_slices D T s.core
  rw [receiver_core_take,mailboxToFlight_exact]
  simp only [Option.map_some]
  have ho : receiverReplyOffset T D ≤ (M6SimQPT.receiverCore P T D).width := by
    have hTake := congrArg List.length hp
    rw [List.length_take, length_word, List.length_append,List.length_append,
      receiverStable_length,length_word,length_word,← receiverReplyOffset] at hTake
    omega
  have he : (word (receiverMemory P T D) s).take (receiverReplyOffset T D) =
      (word (M6SimQPT.receiverCore P T D) s.core).take (receiverReplyOffset T D) := by
    rw [receiver_memory_word D T,word_prod]
    apply List.take_append_of_le_length
    simpa only [length_word] using ho
  rw [he,hp,ht,receiver_memory_word D T,word_prod,receiver_core_layout]
  simp only [receiverStableWord,receiverControlWord,List.append_assoc]

def receiverQuietWord (q s : List Bool) : List Bool :=
  let inbox := receiverBoxSlice T D s
  let incoming := receiverInputWord D q inbox
  let silent := List.replicate (realReply P D).width false
  if header q = [false,true] then
    (if party q then inbox else receiverReadMailbox D T s) ++ s
  else if incoming.headD false then silent ++ receiverQuietUpdate D T s incoming
  else silent ++ s

private theorem quiet_message (s : ReceiverRuntime.Memory P) (m : FS.Message P) (r : ReceiverResult P)
    (h : receiverMessagePlan s.core m (some m) = .quiet r) :
    r = (none,⟨{s.core with rOut := some (FS.ReceiverExchange.encode m)},some m⟩) := by
  cases hp : s.core.phase <;> cases m <;> simp [receiverMessagePlan,hp] at h <;> simpa only [hp] using h.symm

theorem receiverQuietWord_exact (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P)
    (r : ReceiverResult P) (h : receiverPlan q s = .quiet r) :
    receiverQuietWord D T (word (schedule P D) q) (word (receiverMemory P T D) s) =
      word (receiverResultCode P D T) r := by
  have hnil : List.replicate (realReply P D).width false = word (realReply P D) none := by
    rw [realReply,option_none_word,option_width]
  have hpres (m : Option (FS.Message P)) :
      (word (realReply P D) m).headD false = m.isSome := M6HonestQPTFrame.isSomeWord (message P D) m
  simp only [receiverQuietWord,receiverBoxSlice_exact,receiverInputWord_exact,hnil,
    receiverReadMailbox_exact,hpres]
  cases q with
  | read i =>
    obtain ⟨hh,hp⟩ := read_exact D i
    rw [hh,hp]
    obtain rfl := show r = _ from ReceiverPlan.quiet.inj h.symm
    rcases fin_two_cases i with rfl | rfl <;> simp [receiverResultCode,word_prod]
  | deliver i =>
    obtain ⟨hh,_⟩ := deliver_exact D i
    rw [hh]
    rcases fin_two_cases i with rfl | rfl
    · cases he : s.inbox with
      | none =>
        have hr : r = (none,s) := by simpa [receiverPlan,he] using h.symm
        simp [receiverInputMessage,he,hr,receiverResultCode,word_prod]
      | some m =>
        have hr := quiet_message s m r (by simpa [receiverPlan,he] using h)
        simp [receiverInputMessage,he,hr,receiverQuietUpdate_exact,receiverResultCode,word_prod]
    · have hr : r = (none,s) := by simpa [receiverPlan] using h.symm
      simp [receiverInputMessage,hr,receiverResultCode,word_prod]
  | inject i m =>
    obtain ⟨hh,_,_⟩ := inject_exact D i m
    rw [hh]
    rcases fin_two_cases i with rfl | rfl
    · have hr : r = (none,s) := by simpa [receiverPlan] using h.symm
      simp [receiverInputMessage,hr,receiverResultCode,word_prod]
    · have hr := quiet_message s m r (by simpa [receiverPlan] using h)
      simp [receiverInputMessage,hr,receiverQuietUpdate_exact,receiverResultCode,word_prod]

variable {F : ℕ → Params} {D' : ∀ k, Fields (F k)} {T' : ∀ k, TapeFields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {q s : X → List Bool}

theorem receiverQuietWord_ppt (w : WidthFields F T' D' H tail)
    (hk : ComputableInPolyTime k i encUnary) (hq : ComputableInPolyTime q i encBits)
    (hs : ComputableInPolyTime s i encBits) :
    ComputableInPolyTime (fun x => receiverQuietWord (D' (k x)) (T' (k x)) (q x) (s x)) i encBits := by
  have hw := (receiverCoreWidth_ppt w).comp hk
  have hbox := bitsDropWithInput hs hw
  have hc := bitsTakeWithInput hs hw
  have hin := receiverInputWord_ppt w hk hq hbox
  have hst := (receiverStableWidth_ppt w).comp hk
  have hph := (width_receiverStage w).comp hk
  have hflight := (width_option (width_flight w)).comp hk
  have hoff := unary_add' (unary_add' hst hph) hflight
  have hout := flightToMailbox_ppt w hk (slice_lift hs (unary_add' hst hph) hflight)
  have hsilent := (bitsReplicate false).comp ((width_option (width_message w)).comp hk)
  have hup := bitsAppend (bitsAppend (bitsAppend (bitsTakeWithInput hs hoff) (mailboxToFlight_ppt w hk hin))
    (bitsDropWithInput hc (unary_add' hoff hflight))) hin
  have hh : ComputableInPolyTime (fun x => header (q x)) i encBits := bitsTakeWithInput hq (const 2)
  have hp : ComputableInPolyTime (fun x => party (q x)) i encBool :=
    (headD false).comp (bitsDropWithInput hq (const 2))
  have hr := bitsAppend (hp.ite hbox hout) hs
  have hi : ComputableInPolyTime (fun x => (receiverInputWord (D' (k x)) (q x) (receiverBoxSlice (T' (k x)) (D' (k x)) (s x))).headD false) i encBool :=
    (headD false).comp hin
  have he := hi.ite (bitsAppend hsilent hup) (bitsAppend hsilent hs)
  exact ((decide_eq' hh (const [false,true])).ite hr he).of_enc_eq fun x => by
    simp only [receiverQuietWord,receiverQuietUpdate,receiverReadMailbox,receiverReplyOffset,decide_eq_true_eq]
    rfl
end EchoOT.BatchOT.Global.M6SimQPTExplicit
