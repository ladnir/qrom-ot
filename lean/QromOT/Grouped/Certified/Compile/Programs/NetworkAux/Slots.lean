import QromOT.Grouped.Certified.Compile.Programs.Start
import QromOT.Grouped.Certified.Compile.Programs.Body
import QromOT.Grouped.Certified.Compile.Programs.Reply
import QromOT.Grouped.Certified.Compile.Programs.Check
import QromOT.Grouped.Certified.Compile.Programs.Payload
import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Words

/-! # X1n: the memory slots of the network activation

* the memory slots read and written by the activation, at their field codes (`rd_fr`, `wr_fs`,
  ...), and polynomial-time lemmas for the word pieces (`mailWord_lift`, `phaseW_lift`, ...);
* `Compiled.replyFull`: the landed `Compiled.reply` (X1p2b) with the landed `Compiled.makeBody`
  (X1p2a) as its body.

The sub-programs `Compiled.start` (X1p1), `Compiled.check` (X1p3), `Compiled.payload` and
`Compiled.finish` (X1p4) are imported here and used directly by `Sender.lean`, `Receiver.lean`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs (pairs choice flight5 flight6 output option)
open CertifiedNetworkPorts (word)
open FS.Growing FourWay


section Reply
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}

/-- X1p2b with the X1p2a body: `Compiled.reply` at `δ = s.difference.val`. -/
def Compiled.replyFull (F : Fetcher Op i κ) (hF : F.Orders)
    (hκ : ComputableInPolyTime κ i encUnary) (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
    (k : (a : α) → (shape (κ a)).First)
    (hk : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (k a)) i encBits) :
    Compiled F (fun a => (Wire.response (κ a)).prod (bitsCode (label (κ a))))
      (fun a => Reads.reply (s a) (k a)) :=
  Compiled.reply F hF hκ s hs k hk
    (Compiled.makeBody F hF hκ s hs k hk (fun a => (s a).difference.val)
      (ReplyAux.differenceVal_ppt hκ s hs))

end Reply

namespace NetworkAux
open HonestQPTFrame (slice put slice_lift put_lift)
open CertifiedPartyUniform (maxWidth maxWidth_ppt tagWord)
open FourWay.State (memoryCode memFromSender memFromReceiver memDeltaSlot memSentSlot memPairsSlot
  memChoiceSlot memPhase memR memS memRMatrix)

/-! ## The memory slots at their field codes -/

section Slots
variable (k : ℕ) (m : (shape k).Memory)

theorem rd_fs : rd memFromSender k (word (memoryCode k) m) = word (Wire.realReply k) m.fromSender :=
  memFromSender.slice_word k m

theorem rd_fr :
    rd memFromReceiver k (word (memoryCode k) m) = word (Wire.realReply k) m.fromReceiver :=
  memFromReceiver.slice_word k m

theorem rd_delta :
    rd memDeltaSlot k (word (memoryCode k) m) = word (option (bitsCode (label k))) m.delta :=
  memDeltaSlot.slice_word k m

theorem rd_sent : rd memSentSlot k (word (memoryCode k) m) = [m.sent] :=
  (memSentSlot.slice_word k m).trans (State.word_bool m.sent)

theorem rd_pairs : rd memPairsSlot k (word (memoryCode k) m) =
    word (option (pairs (batch k) (Wire.fields k))) m.pairs :=
  memPairsSlot.slice_word k m

theorem rd_choice :
    rd memChoiceSlot k (word (memoryCode k) m) = word (option (choice (batch k))) m.choice :=
  memChoiceSlot.slice_word k m

theorem rd_phase : rd memPhase k (word (memoryCode k) m) = word (State.phase k) m.phase :=
  memPhase.slice_word k m

theorem rd_r : rd memR k (word (memoryCode k) m) = word (State.receiver k) m.r :=
  memR.slice_word k m

theorem rd_s : rd memS k (word (memoryCode k) m) = word (State.sender k) m.s :=
  memS.slice_word k m

theorem rd_matrix : rd memRMatrix k (word (memoryCode k) m) = word (gridCode (n k) (n k)) m.r.matrix :=
  memRMatrix.slice_word k m

theorem wr_fs (v : Option (shape k).Message) :
    wr memFromSender k (word (memoryCode k) m) (word (Wire.realReply k) v) =
      word (memoryCode k) {m with fromSender := v} :=
  memFromSender.put_word k m v

theorem wr_fr (v : Option (shape k).Message) :
    wr memFromReceiver k (word (memoryCode k) m) (word (Wire.realReply k) v) =
      word (memoryCode k) {m with fromReceiver := v} :=
  memFromReceiver.put_word k m v

theorem wr_delta (v : Option (batch k).L) :
    wr memDeltaSlot k (word (memoryCode k) m) (word (option (bitsCode (label k))) v) =
      word (memoryCode k) {m with delta := v} :=
  memDeltaSlot.put_word k m v

theorem wr_sent (v : Bool) :
    wr memSentSlot k (word (memoryCode k) m) [v] = word (memoryCode k) {m with sent := v} := by
  rw [← State.word_bool v]
  exact memSentSlot.put_word k m v

theorem wr_phase (v : Phase (batch k)) :
    wr memPhase k (word (memoryCode k) m) (word (State.phase k) v) =
      word (memoryCode k) {m with phase := v} :=
  memPhase.put_word k m v

end Slots

/-! ## Polynomial time of the word pieces -/

section Lift
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} (hk : ComputableInPolyTime k e encUnary)
include hk

theorem rd_lift {G : ℕ → Type} (s : State.Slot memoryCode G) {w : I → List Bool}
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => rd s (k x) (w x)) e encBits := s.slice_ppt hk hw

theorem wr_lift {G : ℕ → Type} (s : State.Slot memoryCode G) {w v : I → List Bool}
    (hw : ComputableInPolyTime w e encBits) (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x => wr s (k x) (w x) (v x)) e encBits := s.put_ppt hk hw hv

theorem mailWord_lift (j : Fin 4) {pw : I → List Bool} (hpw : ComputableInPolyTime pw e encBits) :
    ComputableInPolyTime (fun x => mailWord (k x) j (pw x)) e encBits := by
  have hpad : ComputableInPolyTime (fun x => msgPad (k x) j) e encUnary :=
    unary_sub' ((maxWidth_ppt Wire.width_messageFields).comp hk) ((Wire.width_messageFields j).comp hk)
  refine (bitsAppend (const [true]) (bitsAppend (bitsAppend (const (tagWord j)) hpw)
    ((bitsReplicate false).comp hpad))).of_enc_eq fun x => ?_
  simp [mailWord]

theorem phaseW_lift (j : Fin 4) {pw : I → List Bool} (hpw : ComputableInPolyTime pw e encBits) :
    ComputableInPolyTime (fun x => phaseW (k x) j (pw x)) e encBits := by
  have hpad : ComputableInPolyTime
      (fun x => State.phasePayload (k x) - (State.phaseFields (k x) j).width) e encUnary :=
    unary_sub' ((maxWidth_ppt fun i => (State.uniform_phaseFields i).width).comp hk)
      ((State.uniform_phaseFields j).width.comp hk)
  exact bitsAppend (bitsAppend (const (tagWord j)) hpw) ((bitsReplicate false).comp hpad)

omit hk in
theorem mailIs_lift (j : Fin 4) {w : I → List Bool} (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => mailIs j (w x)) e encBool :=
  ((headD false).comp hw).bool_and' (decide_eq'
    (slice_lift hw (const 1) (const 2)) (const (tagWord j)))

omit hk in
theorem phaseIs_lift (j : Fin 4) {w : I → List Bool} (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => phaseIs j (w x)) e encBool :=
  decide_eq' (slice_lift hw (const 0) (const 2)) (const (tagWord j))

theorem mailNone_lift :
    ComputableInPolyTime (fun x => List.replicate (Wire.realReply (k x)).width false) e encBits :=
  (bitsReplicate false).comp (Wire.width_realReply.comp hk)

end Lift

end NetworkAux

end QromOT.BatchOT.Grouped.Lattice.Certified
