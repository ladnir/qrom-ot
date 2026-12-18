import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Slots

/-! # X1n: the sender activation, compiled

`Shape.senderStep m` has three leaves (`senderStep_eq`):

* `isReply m` (the receiver's keys are in the mailbox, no difference yet, nothing sent): the
  reply `Reads.reply m.s k` followed by `replyPost` (store the difference, post the response);
* `isPayload m` (a correction is in the mailbox, the difference and the pairs are known, nothing
  sent): `Reads.payload` followed by `payPost`;
* otherwise `pure (none, m)`.

The arguments of the sub-programs are read from the memory word with full codes (`keysOf`,
`pairsOf`, `deltaOf`, `corrOf`), so they are total with polynomial-time words; on the leaf
where a program runs they are the matched values. The two tests and the two postprocessings are
word functions of the memory word (`isReplyW`, `isPayloadW`, `replyPostW`, `payPostW`), exact on
canonical words. `Compiled.senderStep` glues the leaves with `Compiled.ite`.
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
open CertifiedPartyUniform (word_prod length_word)
open FS.Growing FourWay

namespace NetworkAux
open HonestQPTFrame (slice put)
open FourWay.State (memoryCode memFromSender memFromReceiver memDeltaSlot memSentSlot memPairsSlot
  memS)

/-! ## The typed leaves -/

section Typed
variable {k : ℕ}

/-- The reply leaf: keys in the mailbox, no difference, nothing sent. -/
def isReply (m : (shape k).Memory) : Bool :=
  match m.fromReceiver, m.delta, m.sent with
  | some (.keys _), none, false => true
  | _, _, _ => false

/-- The payload leaf: a correction in the mailbox, the difference and the pairs known, nothing
sent. -/
def isPayload (m : (shape k).Memory) : Bool :=
  match m.fromReceiver, m.delta, m.sent, m.pairs with
  | some (.correction _), some _, false, some _ => true
  | _, _, _, _ => false

/-- The pairs of the memory (the value on `some`). -/
def pairsOf (m : (shape k).Memory) : (batch k).Pairs :=
  optOf (pairs (batch k) (Wire.fields k)) (Wire.full_pi (Wire.full_pi (Wire.full_plain k) 2) _)
    m.pairs

/-- The difference of the memory (the value on `some`). -/
def deltaOf (m : (shape k).Memory) : (batch k).L :=
  optOf (bitsCode (label k)) (Wire.full_bits _) m.delta

/-- After the reply: store the difference and post the response. -/
def replyPost (m : (shape k).Memory) (R : (shape k).Response × (batch k).L) : (shape k).Step :=
  (some (.response R.1), {m with delta := some R.2, fromSender := some (.response R.1)})

/-- The reply leaf, total. -/
def replyB (m : (shape k).Memory) : (shape k).Code (shape k).Step :=
  replyPost m <$> Reads.reply m.s (keysOf k m.fromReceiver)

/-- After the payload: mark it sent and post it. -/
def payPost (m : (shape k).Memory) (Y : Payload (batch k)) : (shape k).Step :=
  (some (.payload Y), {m with sent := true, fromSender := some (.payload Y)})

/-- The payload leaf, total. -/
def payB (m : (shape k).Memory) : (shape k).Code (shape k).Step :=
  payPost m <$> Reads.payload m.s (pairsOf m) (deltaOf m) (corrOf k m.fromReceiver)

/-- **The sender activation by its three leaves.** -/
theorem senderStep_eq (m : (shape k).Memory) :
    Shape.senderStep m = if isReply m = true then replyB m else
      if isPayload m = true then payB m else pure (none, m) := by
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases fr with _ | (y | y | y | y) <;> rcases dl with _ | dl <;> cases sn <;>
    rcases pr with _ | pr <;>
    simp only [Shape.senderStep, isReply, isPayload, Bool.false_eq_true, ↓reduceIte]
  · rw [replyB, keysOf_keys, map_eq_bind_pure_comp]; rfl
  · rw [replyB, keysOf_keys, map_eq_bind_pure_comp]; rfl
  · rw [payB, pairsOf, deltaOf, corrOf_correction, optOf_some, optOf_some, map_eq_bind_pure_comp]
    rfl

end Typed

/-! ## The leaves on words -/

/-- `isReply` on the memory word. -/
def isReplyW (k : ℕ) (w : List Bool) : Bool :=
  mailIs 0 (rd memFromReceiver k w) && !(rd memDeltaSlot k w).headD false &&
    !(rd memSentSlot k w).headD false

/-- `isPayload` on the memory word. -/
def isPayloadW (k : ℕ) (w : List Bool) : Bool :=
  mailIs 2 (rd memFromReceiver k w) && (rd memDeltaSlot k w).headD false &&
    !(rd memSentSlot k w).headD false && (rd memPairsSlot k w).headD false

/-- `replyPost` on words: the memory word and the reply output word. -/
def replyPostW (k : ℕ) (mw w : List Bool) : List Bool :=
  mailWord k 1 (w.take (Wire.response k).width) ++
    wr memFromSender k (wr memDeltaSlot k mw (true :: w.drop (Wire.response k).width))
      (mailWord k 1 (w.take (Wire.response k).width))

/-- `payPost` on words: the memory word and the payload word. -/
def payPostW (k : ℕ) (mw w : List Bool) : List Bool :=
  mailWord k 3 w ++ wr memFromSender k (wr memSentSlot k mw [true]) (mailWord k 3 w)

section Exact
variable {k : ℕ} (m : (shape k).Memory)

theorem isReplyW_word : isReplyW k (word (memoryCode k) m) = isReply m := by
  rw [isReplyW, rd_fr, rd_delta, rd_sent, mailIs_word, opt_head]
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases fr with _ | (y | y | y | y) <;> rcases dl with _ | dl <;> cases sn <;> rfl

theorem isPayloadW_word : isPayloadW k (word (memoryCode k) m) = isPayload m := by
  rw [isPayloadW, rd_fr, rd_delta, rd_sent, rd_pairs, mailIs_word, opt_head, opt_head]
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases fr with _ | (y | y | y | y) <;> rcases dl with _ | dl <;> cases sn <;>
    rcases pr with _ | pr <;> rfl

theorem replyPostW_word (R : (shape k).Response × (batch k).L) :
    replyPostW k (word (memoryCode k) m) (word ((Wire.response k).prod (bitsCode (label k))) R) =
      word ((Wire.realReply k).prod (memoryCode k)) (replyPost m R) := by
  have ht : (word ((Wire.response k).prod (bitsCode (label k))) R).take (Wire.response k).width =
      word (Wire.response k) R.1 := by
    rw [word_prod]; exact List.take_left' (length_word _ _)
  have hd : (word ((Wire.response k).prod (bitsCode (label k))) R).drop (Wire.response k).width =
      word (bitsCode (label k)) R.2 := by
    rw [word_prod]; exact List.drop_left' (length_word _ _)
  rw [replyPostW, ht, hd, ← mail_response, ← opt_some, wr_delta, wr_fs, word_prod]
  rfl

theorem payPostW_word (Y : Payload (batch k)) :
    payPostW k (word (memoryCode k) m) (word (flight6 (batch k) (Wire.fields k)) Y) =
      word ((Wire.realReply k).prod (memoryCode k)) (payPost m Y) := by
  rw [payPostW, ← mail_payload, wr_sent, wr_fs, word_prod]
  rfl

end Exact

section Lift
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} (hk : ComputableInPolyTime k e encUnary)
  {mw w : I → List Bool} (hmw : ComputableInPolyTime mw e encBits)
include hk hmw

theorem isReplyW_lift : ComputableInPolyTime (fun x => isReplyW (k x) (mw x)) e encBool :=
  ((mailIs_lift 0 (rd_lift hk memFromReceiver hmw)).bool_and'
    (bool_not.comp ((headD false).comp (rd_lift hk memDeltaSlot hmw)))).bool_and'
    (bool_not.comp ((headD false).comp (rd_lift hk memSentSlot hmw)))

theorem isPayloadW_lift : ComputableInPolyTime (fun x => isPayloadW (k x) (mw x)) e encBool :=
  (((mailIs_lift 2 (rd_lift hk memFromReceiver hmw)).bool_and'
    ((headD false).comp (rd_lift hk memDeltaSlot hmw))).bool_and'
    (bool_not.comp ((headD false).comp (rd_lift hk memSentSlot hmw)))).bool_and'
    ((headD false).comp (rd_lift hk memPairsSlot hmw))

theorem replyPostW_lift (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => replyPostW (k x) (mw x) (w x)) e encBits := by
  have hR := bitsTakeWithInput hw (Wire.width_response.comp hk)
  have hd : ComputableInPolyTime (fun x => true :: (w x).drop (Wire.response (k x)).width) e
      encBits :=
    (bitsAppend (const [true]) (bitsDropWithInput hw (Wire.width_response.comp hk))).of_enc_eq
      fun _ => rfl
  have hrep := mailWord_lift hk 1 hR
  exact bitsAppend hrep (wr_lift hk memFromSender (wr_lift hk memDeltaSlot hmw hd) hrep)

theorem payPostW_lift (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => payPostW (k x) (mw x) (w x)) e encBits := by
  have hrep := mailWord_lift hk 3 hw
  exact bitsAppend hrep (wr_lift hk memFromSender (wr_lift hk memSentSlot hmw (const [true])) hrep)

end Lift

end NetworkAux

/-! ## The compiled sender activation -/

open NetworkAux

section Compile
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (m : (a : α) → (shape (κ a)).Memory)
  (hm : ComputableInPolyTime (fun a => word (memoryCodeX2.code (κ a)) (m a)) i encBits)

local notation "fst" => ComputableInPolyTime.fst i encBits
local notation "snd" => ComputableInPolyTime.snd i encBits

include hκ hm

theorem NetworkAux.fr_ppt :
    ComputableInPolyTime (fun a => word (Wire.realReply (κ a)) (m a).fromReceiver) i encBits :=
  (rd_lift hκ State.memFromReceiver hm).of_enc_eq fun _ => congrArg encBits (rd_fr _ _).symm

theorem NetworkAux.fs_ppt :
    ComputableInPolyTime (fun a => word (Wire.realReply (κ a)) (m a).fromSender) i encBits :=
  (rd_lift hκ State.memFromSender hm).of_enc_eq fun _ => congrArg encBits (rd_fs _ _).symm

theorem NetworkAux.sender_ppt :
    ComputableInPolyTime (fun a => word (State.sender (κ a)) (m a).s) i encBits :=
  (rd_lift hκ State.memS hm).of_enc_eq fun _ => congrArg encBits (rd_s _ _).symm

theorem NetworkAux.receiver_ppt :
    ComputableInPolyTime (fun a => word (State.receiver (κ a)) (m a).r) i encBits :=
  (rd_lift hκ State.memR hm).of_enc_eq fun _ => congrArg encBits (rd_r _ _).symm

theorem NetworkAux.idle_ppt :
    ComputableInPolyTime
      (fun a => word ((Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a))) (none, m a)) i
      encBits :=
  (bitsAppend (mailNone_lift hκ) hm).of_enc_eq fun a => by
    rw [word_prod, mail_none]

/-- The reply leaf, compiled. -/
def Compiled.replyLeaf :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => replyB (m a)) :=
  Compiled.map F
    (Compiled.replyFull F hF hκ (fun a => (m a).s) (sender_ppt hκ m hm)
      (fun a => keysOf (κ a) (m a).fromReceiver)
      (decAt_lift (fun a => Wire.first (κ a)) (fun a => Wire.full_first (κ a))
        (Wire.width_first.comp hκ) (const 3) (fr_ppt hκ m hm)))
    (fun a => replyPost (m a)) (fun x => replyPostW (κ x.1) (word (memoryCodeX2.code (κ x.1)) (m x.1)) x.2)
    (replyPostW_lift (hκ.comp fst) (hm.comp fst) snd)
    (fun a R => replyPostW_word (m a) R)

/-- The payload leaf, compiled. -/
def Compiled.payLeaf :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => payB (m a)) :=
  Compiled.map F
    (Compiled.payload F hF hκ (fun a => (m a).s) (sender_ppt hκ m hm) (fun a => pairsOf (m a))
      (decAt_lift (fun a => pairs (batch (κ a)) (Wire.fields (κ a)))
        (fun a => Wire.full_pi (Wire.full_pi (Wire.full_plain (κ a)) 2) _)
        (State.uniform_pairs.width.comp hκ) (const 1)
        ((rd_lift hκ State.memPairsSlot hm).of_enc_eq fun _ => congrArg encBits (rd_pairs _ _).symm))
      (fun a => deltaOf (m a))
      (decAt_lift (fun a => bitsCode (label (κ a))) (fun _ => Wire.full_bits _)
        (State.uniform_label.width.comp hκ) (const 1)
        ((rd_lift hκ State.memDeltaSlot hm).of_enc_eq fun _ => congrArg encBits (rd_delta _ _).symm))
      (fun a => corrOf (κ a) (m a).fromReceiver)
      (decAt_lift (fun a => flight5 (batch (κ a)) (Wire.fields (κ a)))
        (fun a => Wire.full_flight5 (κ a)) (Wire.width_flight5.comp hκ) (const 3)
        (fr_ppt hκ m hm)))
    (fun a => payPost (m a)) (fun x => payPostW (κ x.1) (word (memoryCodeX2.code (κ x.1)) (m x.1)) x.2)
    (payPostW_lift (hκ.comp fst) (hm.comp fst) snd)
    (fun a Y => payPostW_word (m a) Y)

/-- **X1n: the sender activation, compiled**, for every fetcher with the orders and every
memory family with a polynomial-time word. -/
def Compiled.senderStep :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => Shape.senderStep (m a)) :=
  Compiled.ofEq F
    (Compiled.ite F (fun a => isReply (m a) = true)
      ((isReplyW_lift hκ hm).of_enc_eq fun a => congrArg encBool
        ((Bool.decide_eq_true).trans (isReplyW_word (m a)).symm))
      (Compiled.replyLeaf F hF hκ m hm)
      (Compiled.ite F (fun a => isPayload (m a) = true)
        ((isPayloadW_lift hκ hm).of_enc_eq fun a => congrArg encBool
          ((Bool.decide_eq_true).trans (isPayloadW_word (m a)).symm))
        (Compiled.payLeaf F hF hκ m hm)
        (Compiled.pure F (fun a => (none, m a)) (idle_ppt hκ m hm))))
    fun a => (senderStep_eq (m a)).symm

end Compile

end QromOT.BatchOT.Grouped.Lattice.Certified
