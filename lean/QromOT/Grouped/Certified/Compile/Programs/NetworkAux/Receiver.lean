import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Sender

/-! # X1n: the receiver activation, compiled

`Shape.receiverStep b m` has four leaves (`receiverStep_eq`):

* `isStart b m` (phase `start`, start allowed): `Reads.start m.r`, then `startPost` (phase
  `checking d`, post the keys);
* `isCheck m` (phase `checking d`, a response in the mailbox, the choice known):
  `Reads.check m.r d R`, then `checkPost` (abort, or phase `waiting x` and post the correction
  `Shape.correct m.r σ x`, computed by `LinearWord.correctWord`);
* `isFinish m` (phase `waiting x`, a payload in the mailbox, the choice known):
  `Reads.finish m.r σ x Y`, then `finishPost` (phase `done`);
* otherwise `pure (none, m)`.

As for the sender, the sub-program arguments are read from the memory word with full codes
(`digestOf`, `responseOf`, `choiceOf`, `labelsOf`, `payOf`).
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
open CertifiedPartyUniform (word_prod length_word option_none_word)
open FS.Growing FourWay

namespace NetworkAux
open HonestQPTFrame (slice put)
open CheckAux (normWord normWord_ppt)
open FourWay.State (memoryCode memFromSender memFromReceiver memChoiceSlot memPhase memRMatrix)

/-! ## The typed leaves -/

section Typed
variable {k : ℕ}

/-- The start leaf: phase `start` and the start allowed. -/
def isStart (b : Bool) (m : (shape k).Memory) : Bool :=
  match m.phase with
  | .start => b
  | _ => false

/-- The check leaf: phase `checking`, a response in the mailbox, the choice known. -/
def isCheck (m : (shape k).Memory) : Bool :=
  match m.phase, m.fromSender, m.choice with
  | .checking _, some (.response _), some _ => true
  | _, _, _ => false

/-- The finish leaf: phase `waiting`, a payload in the mailbox, the choice known. -/
def isFinish (m : (shape k).Memory) : Bool :=
  match m.phase, m.fromSender, m.choice with
  | .waiting _, some (.payload _), some _ => true
  | _, _, _ => false

/-- The choice of the memory (the value on `some`). -/
def choiceOf (m : (shape k).Memory) : (batch k).Choice :=
  optOf (choice (batch k)) (Wire.full_pi Wire.full_zmod2 _) m.choice

/-- After the first message: phase `checking d`, post the keys. -/
def startPost (m : (shape k).Memory) (kd : (shape k).First × BitVec (batch k).wb) :
    (shape k).Step :=
  (some (.keys kd.1), {m with phase := .checking kd.2, fromReceiver := some (.keys kd.1)})

def startB (m : (shape k).Memory) : (shape k).Code (shape k).Step :=
  startPost m <$> Reads.start m.r

/-- After the check: abort, or phase `waiting x` and post the correction. -/
def checkPost (m : (shape k).Memory) :
    Option ((batch k).Row → (batch k).L) → (shape k).Step
  | none => (none, {m with phase := .done .aborted})
  | some x =>
    (some (.correction (Shape.correct m.r (choiceOf m) x)),
      {m with
        phase := .waiting x
        fromReceiver := some (.correction (Shape.correct m.r (choiceOf m) x))})

def checkB (m : (shape k).Memory) : (shape k).Code (shape k).Step :=
  checkPost m <$> Reads.check m.r (digestOf k m.phase) (responseOf k m.fromSender)

/-- After the outputs: phase `done`. -/
def finishPost (m : (shape k).Memory) (y : (batch k).Output) : (shape k).Step :=
  (none, {m with phase := .done (.delivered y)})

def finishB (m : (shape k).Memory) : (shape k).Code (shape k).Step :=
  finishPost m <$> Reads.finish m.r (choiceOf m) (labelsOf k m.phase) (payOf k m.fromSender)

/-- **The receiver activation by its four leaves.** -/
theorem receiverStep_eq (b : Bool) (m : (shape k).Memory) :
    Shape.receiverStep b m = if isStart b m = true then startB m else
      if isCheck m = true then checkB m else
      if isFinish m = true then finishB m else pure (none, m) := by
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases ph with _ | d | x | v
  · cases b <;> simp only [Shape.receiverStep, isStart, isCheck, isFinish, Bool.false_eq_true,
      ↓reduceIte]
    rw [startB, map_eq_bind_pure_comp]; rfl
  · rcases fs with _ | (y | y | y | y) <;> rcases ch with _ | σ <;>
      simp only [Shape.receiverStep, isStart, isCheck, isFinish, Bool.false_eq_true, ↓reduceIte]
    simp only [checkB, digestOf_checking, responseOf_response, map_eq_bind_pure_comp]
    congr 1
    funext res
    cases res <;> simp [checkPost, choiceOf, optOf_some]
  · rcases fs with _ | (y | y | y | y) <;> rcases ch with _ | σ <;>
      simp only [Shape.receiverStep, isStart, isCheck, isFinish, Bool.false_eq_true, ↓reduceIte]
    simp only [finishB, choiceOf, optOf_some, labelsOf_waiting, payOf_payload,
      map_eq_bind_pure_comp]
    rfl
  · rcases fs with _ | (y | y | y | y) <;> rcases ch with _ | σ <;>
      simp only [Shape.receiverStep, isStart, isCheck, isFinish, Bool.false_eq_true, ↓reduceIte]

end Typed

/-! ## The leaves on words -/

def isStartW (b : Bool) (k : ℕ) (w : List Bool) : Bool := b && phaseIs 0 (rd memPhase k w)

def isCheckW (k : ℕ) (w : List Bool) : Bool :=
  phaseIs 1 (rd memPhase k w) && mailIs 1 (rd memFromSender k w) &&
    (rd memChoiceSlot k w).headD false

def isFinishW (k : ℕ) (w : List Bool) : Bool :=
  phaseIs 2 (rd memPhase k w) && mailIs 3 (rd memFromSender k w) &&
    (rd memChoiceSlot k w).headD false

/-- `startPost` on words. -/
def startPostW (k : ℕ) (mw w : List Bool) : List Bool :=
  mailWord k 0 (w.take (Wire.first k).width) ++
    wr memFromReceiver k (wr memPhase k mw (phaseW k 1 (w.drop (Wire.first k).width)))
      (mailWord k 0 (w.take (Wire.first k).width))

/-- The correction word of `checkPost` from the memory word and the label word. -/
def corrW (k : ℕ) (mw xw : List Bool) : List Bool :=
  LinearWord.correctWord k (rd memRMatrix k mw)
    (normWord (choice (batch k)).width ((rd memChoiceSlot k mw).drop 1)) xw

/-- `checkPost` on words. -/
def checkPostW (k : ℕ) (mw w : List Bool) : List Bool :=
  if w.headD false then
    mailWord k 2 (corrW k mw (w.drop 1)) ++
      wr memFromReceiver k (wr memPhase k mw (phaseW k 2 (w.drop 1)))
        (mailWord k 2 (corrW k mw (w.drop 1)))
  else
    List.replicate (Wire.realReply k).width false ++
      wr memPhase k mw
        (phaseW k 3 (List.replicate (1 + (output (batch k) (Wire.fields k)).width) false))

/-- `finishPost` on words. -/
def finishPostW (k : ℕ) (mw w : List Bool) : List Bool :=
  List.replicate (Wire.realReply k).width false ++ wr memPhase k mw (phaseW k 3 (true :: w))

section Exact
variable {k : ℕ} (m : (shape k).Memory)

theorem isStartW_word (b : Bool) : isStartW b k (word (memoryCode k) m) = isStart b m := by
  rw [isStartW, rd_phase, phaseIs_word]
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases ph with _ | d | x | v <;> cases b <;> rfl

theorem isCheckW_word : isCheckW k (word (memoryCode k) m) = isCheck m := by
  rw [isCheckW, rd_phase, phaseIs_word, rd_fs, mailIs_word, rd_choice, opt_head]
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases ph with _ | d | x | v <;> rcases fs with _ | (y | y | y | y) <;>
    rcases ch with _ | σ <;> rfl

theorem isFinishW_word : isFinishW k (word (memoryCode k) m) = isFinish m := by
  rw [isFinishW, rd_phase, phaseIs_word, rd_fs, mailIs_word, rd_choice, opt_head]
  rcases m with ⟨r, s, ch, pr, ph, dl, sn, fs, fr⟩
  rcases ph with _ | d | x | v <;> rcases fs with _ | (y | y | y | y) <;>
    rcases ch with _ | σ <;> rfl

theorem startPostW_word (kd : (shape k).First × BitVec (batch k).wb) :
    startPostW k (word (memoryCode k) m)
        (word ((Wire.first k).prod (bvCode (batch k).wb)) kd) =
      word ((Wire.realReply k).prod (memoryCode k)) (startPost m kd) := by
  have ht : (word ((Wire.first k).prod (bvCode (batch k).wb)) kd).take (Wire.first k).width =
      word (Wire.first k) kd.1 := by
    rw [word_prod]; exact List.take_left' (length_word _ _)
  have hd : (word ((Wire.first k).prod (bvCode (batch k).wb)) kd).drop (Wire.first k).width =
      word (bvCode (batch k).wb) kd.2 := by
    rw [word_prod]; exact List.drop_left' (length_word _ _)
  rw [startPostW, ht, hd, ← mail_keys, ← phase_checking, wr_phase, wr_fr, word_prod]
  rfl

theorem none_head {X : Type} (c : BitCode X) :
    (word (option c) none).headD false = false := opt_head c none

theorem checkPostW_word (res : Option ((batch k).Row → (batch k).L)) :
    checkPostW k (word (memoryCode k) m)
        (word (option ((bitsCode (label k)).pi (rawRows k))) res) =
      word ((Wire.realReply k).prod (memoryCode k)) (checkPost m res) := by
  cases res with
  | none =>
    rw [checkPostW, none_head]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← otOutput_aborted, ← phase_done, wr_phase, ← mail_none, word_prod]
    rfl
  | some x =>
    have hσ : normWord (choice (batch k)).width
        ((word (option (choice (batch k))) m.choice).drop 1) = word (choice (batch k)) (choiceOf m) :=
      (word_decAt _ _ _ _).symm
    have hx : (word (option ((bitsCode (label k)).pi (rawRows k))) (some x)).drop 1 =
        word ((bitsCode (label k)).pi (rawRows k)) x := by
      rw [opt_some]; rfl
    have hc : corrW k (word (memoryCode k) m) (word ((bitsCode (label k)).pi (rawRows k)) x) =
        word (flight5 (batch k) (Wire.fields k)) (Shape.correct m.r (choiceOf m) x) := by
      rw [corrW, rd_matrix, rd_choice, hσ]
      exact LinearWord.correctWord_exact k m.r (choiceOf m) x
    rw [checkPostW, opt_head, Option.isSome_some]
    simp only [↓reduceIte]
    rw [hx, hc, ← mail_correction, ← phase_waiting, wr_phase, wr_fr, word_prod]
    rfl

theorem finishPostW_word (y : (batch k).Output) :
    finishPostW k (word (memoryCode k) m) (word (output (batch k) (Wire.fields k)) y) =
      word ((Wire.realReply k).prod (memoryCode k)) (finishPost m y) := by
  rw [finishPostW, ← otOutput_delivered, ← phase_done, wr_phase, ← mail_none, word_prod]
  rfl

end Exact

section Lift
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} (hk : ComputableInPolyTime k e encUnary)
  {mw w : I → List Bool} (hmw : ComputableInPolyTime mw e encBits)
include hk hmw

theorem isStartW_lift {b : I → Bool} (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x => isStartW (b x) (k x) (mw x)) e encBool :=
  hb.bool_and' (phaseIs_lift 0 (rd_lift hk memPhase hmw))

theorem isCheckW_lift : ComputableInPolyTime (fun x => isCheckW (k x) (mw x)) e encBool :=
  ((phaseIs_lift 1 (rd_lift hk memPhase hmw)).bool_and'
    (mailIs_lift 1 (rd_lift hk memFromSender hmw))).bool_and'
    ((headD false).comp (rd_lift hk memChoiceSlot hmw))

theorem isFinishW_lift : ComputableInPolyTime (fun x => isFinishW (k x) (mw x)) e encBool :=
  ((phaseIs_lift 2 (rd_lift hk memPhase hmw)).bool_and'
    (mailIs_lift 3 (rd_lift hk memFromSender hmw))).bool_and'
    ((headD false).comp (rd_lift hk memChoiceSlot hmw))

theorem startPostW_lift (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => startPostW (k x) (mw x) (w x)) e encBits := by
  have hrep := mailWord_lift hk 0 (bitsTakeWithInput hw (Wire.width_first.comp hk))
  have hph := phaseW_lift hk 1 (bitsDropWithInput hw (Wire.width_first.comp hk))
  exact bitsAppend hrep (wr_lift hk memFromReceiver (wr_lift hk memPhase hmw hph) hrep)

theorem corrW_lift (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => corrW (k x) (mw x) (w x)) e encBits :=
  LinearWord.correctWord_ppt hk (rd_lift hk memRMatrix hmw)
    (normWord_ppt (State.uniform_choice.width.comp hk)
      (bitsDropWithInput (rd_lift hk memChoiceSlot hmw) (const 1))) hw

theorem checkPostW_lift (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => checkPostW (k x) (mw x) (w x)) e encBits := by
  have hx := bitsDropWithInput hw (const 1)
  have hrep := mailWord_lift hk 2 (corrW_lift hk hmw hx)
  have hsome := bitsAppend hrep
    (wr_lift hk memFromReceiver (wr_lift hk memPhase hmw (phaseW_lift hk 2 hx)) hrep)
  have hab := phaseW_lift hk 3 ((bitsReplicate false).comp
    (unary_add' (const 1) (State.uniform_output.width.comp hk)))
  have hnone := bitsAppend (mailNone_lift hk) (wr_lift hk memPhase hmw hab)
  have hh : ComputableInPolyTime (fun x => (w x).headD false) e encBool := (headD false).comp hw
  exact hh.ite hsome hnone

theorem finishPostW_lift (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => finishPostW (k x) (mw x) (w x)) e encBits := by
  have hy : ComputableInPolyTime (fun x => true :: w x) e encBits :=
    (bitsAppend (const [true]) hw).of_enc_eq fun _ => rfl
  exact bitsAppend (mailNone_lift hk) (wr_lift hk memPhase hmw (phaseW_lift hk 3 hy))

end Lift

end NetworkAux

/-! ## The compiled receiver activation -/

open NetworkAux

section Compile
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (m : (a : α) → (shape (κ a)).Memory)
  (hm : ComputableInPolyTime (fun a => word (memoryCodeX2.code (κ a)) (m a)) i encBits)

local notation "fst" => ComputableInPolyTime.fst i encBits
local notation "snd" => ComputableInPolyTime.snd i encBits

include hκ hm

theorem NetworkAux.phase_ppt :
    ComputableInPolyTime (fun a => word (State.phase (κ a)) (m a).phase) i encBits :=
  (rd_lift hκ State.memPhase hm).of_enc_eq fun _ => congrArg encBits (rd_phase _ _).symm

theorem NetworkAux.choiceOf_ppt :
    ComputableInPolyTime (fun a => word (choice (batch (κ a))) (choiceOf (m a))) i encBits :=
  decAt_lift (fun a => choice (batch (κ a))) (fun _ => Wire.full_pi Wire.full_zmod2 _)
    (State.uniform_choice.width.comp hκ) (const 1)
    ((rd_lift hκ State.memChoiceSlot hm).of_enc_eq fun _ => congrArg encBits (rd_choice _ _).symm)

/-- The start leaf, compiled. -/
def Compiled.startLeaf :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => startB (m a)) :=
  Compiled.map F (Compiled.start F hF hκ (fun a => (m a).r) (receiver_ppt hκ m hm))
    (fun a => startPost (m a))
    (fun x => startPostW (κ x.1) (word (memoryCodeX2.code (κ x.1)) (m x.1)) x.2)
    (startPostW_lift (hκ.comp fst) (hm.comp fst) snd)
    (fun a kd => startPostW_word (m a) kd)

/-- The check leaf, compiled. -/
def Compiled.checkLeaf :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => checkB (m a)) :=
  Compiled.map F
    (Compiled.check F hF hκ (fun a => (m a).r) (receiver_ppt hκ m hm)
      (fun a => digestOf (κ a) (m a).phase)
      (decAt_lift (fun a => bvCode (batch (κ a)).wb) (fun _ => bvCode_full _)
        (digestSize_ppt.comp hκ) (const 2) (phase_ppt hκ m hm))
      (fun a => responseOf (κ a) (m a).fromSender)
      (decAt_lift (fun a => Wire.response (κ a)) (fun a => Wire.full_response (κ a))
        (Wire.width_response.comp hκ) (const 3) (fs_ppt hκ m hm)))
    (fun a => checkPost (m a))
    (fun x => checkPostW (κ x.1) (word (memoryCodeX2.code (κ x.1)) (m x.1)) x.2)
    (checkPostW_lift (hκ.comp fst) (hm.comp fst) snd)
    (fun a res => checkPostW_word (m a) res)

/-- The finish leaf, compiled. -/
def Compiled.finishLeaf :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => finishB (m a)) :=
  Compiled.map F
    (Compiled.finish F hF hκ (fun a => (m a).r) (receiver_ppt hκ m hm) (fun a => choiceOf (m a))
      (choiceOf_ppt hκ m hm) (fun a => labelsOf (κ a) (m a).phase)
      (decAt_lift (fun a => (bitsCode (label (κ a))).pi (rawRows (κ a)))
        (fun _ => Wire.full_pi (Wire.full_bits _) _)
        ((State.uniform_phaseFields 2).width.comp hκ) (const 2) (phase_ppt hκ m hm))
      (fun a => payOf (κ a) (m a).fromSender)
      (decAt_lift (fun a => flight6 (batch (κ a)) (Wire.fields (κ a)))
        (fun a => Wire.full_flight6 (κ a)) (Wire.width_flight6.comp hκ) (const 3)
        (fs_ppt hκ m hm)))
    (fun a => finishPost (m a))
    (fun x => finishPostW (κ x.1) (word (memoryCodeX2.code (κ x.1)) (m x.1)) x.2)
    (finishPostW_lift (hκ.comp fst) (hm.comp fst) snd)
    (fun a y => finishPostW_word (m a) y)

/-- **X1n: the receiver activation, compiled**, for every fetcher with the orders, every
start-bit family and every memory family with polynomial-time words. -/
def Compiled.receiverStep (b : α → Bool) (hb : ComputableInPolyTime b i encBool) :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => Shape.receiverStep (b a) (m a)) :=
  Compiled.ofEq F
    (Compiled.ite F (fun a => isStart (b a) (m a) = true)
      ((isStartW_lift hκ hm hb).of_enc_eq fun a => congrArg encBool
        ((Bool.decide_eq_true).trans (isStartW_word (m a) (b a)).symm))
      (Compiled.startLeaf F hF hκ m hm)
      (Compiled.ite F (fun a => isCheck (m a) = true)
        ((isCheckW_lift hκ hm).of_enc_eq fun a => congrArg encBool
          ((Bool.decide_eq_true).trans (isCheckW_word (m a)).symm))
        (Compiled.checkLeaf F hF hκ m hm)
        (Compiled.ite F (fun a => isFinish (m a) = true)
          ((isFinishW_lift hκ hm).of_enc_eq fun a => congrArg encBool
            ((Bool.decide_eq_true).trans (isFinishW_word (m a)).symm))
          (Compiled.finishLeaf F hF hκ m hm)
          (Compiled.pure F (fun a => (none, m a)) (idle_ppt hκ m hm)))))
    fun a => (receiverStep_eq (b a) (m a)).symm

end Compile

end QromOT.BatchOT.Grouped.Lattice.Certified
