import QromOT.Efficiency.Simulator.Explicit.ReceiverInput
import QromOT.Efficiency.Reduction.Codec.WarmStepFields
import QromOT.Efficiency.Honest.Output

/-! # Total conversion between receiver flights and network mailbox words -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open CertifiedFixedCodec (warmFlightTag warmFlightHas warmFlightHas_exact warmFlightHas_lift warmFlightPack
  warmFlightPack_exact warmFlightPayload)
open HonestQPTFrame (slice slice_lift slice_append inboxHas inboxHas_exact inboxHas_lift
  tag_ppt tag encodeMessage encodeMessage_keys encodeMessage_response encodeMessage_correction encodeMessage_payload)
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def flightToMailbox (D : Fields P) (w : List Bool) : List Bool :=
  if warmFlightHas w 0 then encodeMessage P D [false,false] (slice w 4 (flight1Code P).width)
  else if warmFlightHas w 3 then encodeMessage P D [true,false] (slice w 4 (flight4 P D).width)
  else if warmFlightHas w 4 then encodeMessage P D [false,true] (slice w 4 (flight5 P D).width)
  else if warmFlightHas w 5 then encodeMessage P D [true,true] (slice w 4 (flight6 P D).width)
  else List.replicate (realReply P D).width false

def mailboxToFlight (D : Fields P) (w : List Bool) : List Bool :=
  if inboxHas w [false,false] then warmFlightPack D 0 (slice w 3 (flight1Code P).width)
  else if inboxHas w [true,false] then warmFlightPack D 3 (slice w 3 (flight4 P D).width)
  else if inboxHas w [false,true] then warmFlightPack D 4 (slice w 3 (flight5 P D).width)
  else if inboxHas w [true,true] then warmFlightPack D 5 (slice w 3 (flight6 P D).width)
  else List.replicate (option (flight P D)).width false

private theorem flight_slice (D : Fields P) (f : Flight P) :
    slice (word (option (flight P D)) (some f)) 4 (warmFlightPayload D f).length =
      warmFlightPayload D f := by
  rw [← warmFlightPack_exact]
  unfold warmFlightPack tag
  have h : (true :: tagWord (warmFlightTag f)).length = 4 := rfl
  change slice ((true :: tagWord (warmFlightTag f)) ++ warmFlightPayload D f ++ _) 4 _ = _
  rw [← h]
  exact slice_append (true :: tagWord (warmFlightTag f)) (warmFlightPayload D f) _

private theorem packed_mailbox_slice (D : Fields P) (h body : List Bool) (hh : h.length = 2) :
    slice (encodeMessage P D h body) 3 body.length = body := by
  let p := List.replicate ((message P D).width - h.length - body.length) false
  let q := List.replicate ((realReply P D).width - 1 - (h ++ body ++ p).length) false
  have he : (true :: h).length = 3 := by simp [hh]
  have heq : encodeMessage P D h body = (true :: h) ++ body ++ (p ++ q) := by
    simp [encodeMessage,tag,p,q,List.append_assoc]
  rw [heq,← he]
  exact slice_append (true :: h) body (p ++ q)
theorem flightToMailbox_exact (D : Fields P) (f : Option (Flight P)) :
    flightToMailbox D (word (option (flight P D)) f) = word (realReply P D) (f.bind FS.ReceiverExchange.decode) := by
  have hm : word (realReply P D) none = List.replicate (realReply P D).width false := by
    rw [realReply,option_none_word,option_width]
  unfold flightToMailbox
  simp only [warmFlightHas_exact]
  cases f with
  | none => simp [hm]
  | some f =>
    have hs := flight_slice D f
    cases f with
    | f1 K => simpa [warmFlightTag,FS.ReceiverExchange.decode,← encodeMessage_keys,
        warmFlightPayload,length_word] using congrArg (encodeMessage P D [false,false]) hs
    | f2 h => simp [warmFlightTag,FS.ReceiverExchange.decode,hm]
    | f3 s => simp [warmFlightTag,FS.ReceiverExchange.decode,hm]
    | f4 p => simpa [warmFlightTag,FS.ReceiverExchange.decode,← encodeMessage_response,
        warmFlightPayload,length_word] using congrArg (encodeMessage P D [true,false]) hs
    | f5 p => simpa [warmFlightTag,FS.ReceiverExchange.decode,← encodeMessage_correction,
        warmFlightPayload,length_word] using congrArg (encodeMessage P D [false,true]) hs
    | f6 p => simpa [warmFlightTag,FS.ReceiverExchange.decode,← encodeMessage_payload,
        warmFlightPayload,length_word] using congrArg (encodeMessage P D [true,true]) hs

theorem mailboxToFlight_exact (D : Fields P) (m : Option (FS.Message P)) :
    mailboxToFlight D (word (realReply P D) m) = word (option (flight P D)) (m.map FS.ReceiverExchange.encode) := by
  unfold mailboxToFlight
  simp only [inboxHas_exact]
  cases m with
  | none => simp [option_none_word,option_width]
  | some m =>
    cases m with
    | keys v =>
      simp [HonestQPTFrame.messageTag,FS.ReceiverExchange.encode,← encodeMessage_keys,
        ← length_word (flight1Code P) v,packed_mailbox_slice,
        show warmFlightPack D 0 (word (flight1Code P) v) = _ from warmFlightPack_exact D (.f1 v)]
    | response v =>
      simp [HonestQPTFrame.messageTag,FS.ReceiverExchange.encode,← encodeMessage_response,
        ← length_word (flight4 P D) v,packed_mailbox_slice,
        show warmFlightPack D 3 (word (flight4 P D) v) = _ from warmFlightPack_exact D (.f4 v)]
    | correction v =>
      simp only [HonestQPTFrame.messageTag,Option.any_some,Option.map_some,FS.ReceiverExchange.encode,
        ← encodeMessage_correction,List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,decide_true,decide_false,
        false_and,true_and,ite_false,ite_true]
      rw [← length_word (flight5 P D) v,packed_mailbox_slice D _ _ (by rfl)]
      exact warmFlightPack_exact D (.f5 v)
    | payload v =>
      simp only [HonestQPTFrame.messageTag,Option.any_some,Option.map_some,FS.ReceiverExchange.encode,
        ← encodeMessage_payload,List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,decide_true,decide_false,
        false_and,true_and,ite_false,ite_true]
      rw [← length_word (flight6 P D) v,packed_mailbox_slice D _ _ (by rfl)]
      exact warmFlightPack_exact D (.f6 v)
variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {w : X → List Bool}

theorem flightToMailbox_ppt (b : WidthFields F T D H tail)
    (hk : ComputableInPolyTime k i encUnary) (hw : ComputableInPolyTime w i encBits) :
    ComputableInPolyTime (fun x => flightToMailbox (D (k x)) (w x)) i encBits := by
  let m := (width_message b).comp hk
  let o := (width_option (width_message b)).comp hk
  have enc (h : List Bool) {size : X → ℕ} (hs : ComputableInPolyTime size i encUnary) :=
    tag_ppt (const [true]) (tag_ppt (const h) (slice_lift hw (const 4) hs) m) o
  exact (warmFlightHas_lift 0 hw).ite (enc [false,false] ((width_f1 b).comp hk))
    ((warmFlightHas_lift 3 hw).ite (enc [true,false] ((width_f4 b).comp hk))
      ((warmFlightHas_lift 4 hw).ite (enc [false,true] ((width_f5 b).comp hk))
        ((warmFlightHas_lift 5 hw).ite (enc [true,true] ((width_f6 b).comp hk)) ((bitsReplicate false).comp o))))

theorem mailboxToFlight_ppt (b : WidthFields F T D H tail)
    (hk : ComputableInPolyTime k i encUnary) (hw : ComputableInPolyTime w i encBits) :
    ComputableInPolyTime (fun x => mailboxToFlight (D (k x)) (w x)) i encBits := by
  let m := (width_flight b).comp hk
  have enc (j : Fin 6) {size : X → ℕ} (hs : ComputableInPolyTime size i encUnary) :=
    bitsCons (const true) (tag_ppt (const (tagWord j)) (slice_lift hw (const 3) hs) m)
  exact (inboxHas_lift hw [false,false]).ite (enc 0 ((width_f1 b).comp hk))
    ((inboxHas_lift hw [true,false]).ite (enc 3 ((width_f4 b).comp hk))
      ((inboxHas_lift hw [false,true]).ite (enc 4 ((width_f5 b).comp hk))
        ((inboxHas_lift hw [true,true]).ite (enc 5 ((width_f6 b).comp hk))
          ((bitsReplicate false).comp ((width_option (width_flight b)).comp hk)))))

end QromOT.BatchOT.Global.SimQPTExplicit
