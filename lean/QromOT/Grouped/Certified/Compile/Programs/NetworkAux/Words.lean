import QromOT.Grouped.Certified.Honest.State
import QromOT.Grouped.Certified.Compile.Programs.CheckAux.Plumb

/-! # X1n: word layout of mailboxes, phases and schedules

Pieces of the four-way memory and schedule words read and written by the compiled network
activation (`Compile/Programs/Network.lean`):

* `decAt c h o w`: an arbitrary word read with the full code `c` at offset `o` (`CheckAux.fullDec`
  of the suffix). Its word is `normWord` of the suffix (`word_decAt`), so it is polynomial time
  (`decAt_lift`); on a canonical prefix it is the encoded value (`decAt_of`).
* mailboxes `Option Message` (`Wire.realReply`): `mailWord k j pw` is the word of
  `some m` for `m` with tag `j` and payload word `pw` (`mail_keys`, ...); `mailIs j` tests the
  presence bit and the tag (`mailIs_word`); `keysOf`, `responseOf`, `corrOf`, `payOf` read the
  payloads back (`keysOf_keys`, ...).
* options `optOf` (`optOf_some`); phases `phaseW`, `phaseIs`, `digestOf`, `labelsOf`;
  schedules `schedIs`, `schedBit`, `schedMsg` (`sched_read`, `sched_deliver`, `sched_inject`).
* memory slots `rd s k w`, `wr s k w v` (the `Slot` word programs at parameter `k`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.NetworkAux
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice put tag word_some slice_lift put_lift tag_ppt)
open FS.Growing FourWay
open CheckAux (fullDec normWord word_fullDec normWord_ppt getD_append_left)
open FourWay.State (Slot memoryCode)

/-! ## Reading a full code at an offset -/

/-- An arbitrary word read with the full code `c` from offset `o` on. -/
def decAt {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (o : ℕ) (w : List Bool) : X :=
  fullDec c h (w.drop o)

theorem fullDec_append {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (x : X)
    (rest : List Bool) : fullDec c h (word c x ++ rest) = x := by
  apply c.enc.injective
  rw [fullDec, Function.surjInv_eq h]
  funext t
  rw [getD_append_left _ _ _ (by rw [length_word]; exact t.isLt)]
  change (List.ofFn (c.enc x)).getD t false = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem decAt_of {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (o : ℕ)
    (w : List Bool) (x : X) (rest : List Bool) (hw : w.drop o = word c x ++ rest) :
    decAt c h o w = x := by
  rw [decAt, hw, fullDec_append]

theorem word_decAt {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (o : ℕ)
    (w : List Bool) : word c (decAt c h o w) = normWord c.width (w.drop o) :=
  word_fullDec c h _

theorem decAt_lift {I : Type} {e : I ↪ List Bool} {Y : I → Type} (c : (x : I) → BitCode (Y x))
    (h : ∀ x, Function.Surjective (c x).enc) {o : I → ℕ} {w : I → List Bool}
    (hc : ComputableInPolyTime (fun x => (c x).width) e encUnary)
    (ho : ComputableInPolyTime o e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => word (c x) (decAt (c x) (h x) (o x) (w x))) e encBits :=
  (normWord_ppt hc (bitsDropWithInput hw ho)).of_enc_eq fun x =>
    congrArg encBits (word_decAt (c x) (h x) (o x) (w x))

/-! ## Options -/

theorem opt_some {X : Type} (c : BitCode X) (x : X) : word (option c) (some x) = true :: word c x := by
  rw [word_some, HonestQPTFrame.tag, option_width, length_word]
  simp

/-- The value of an option word, read with a full code (`x` on `some x`). -/
def optOf {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (x : Option X) : X :=
  decAt c h 1 (word (option c) x)

theorem optOf_some {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (x : X) :
    optOf c h (some x) = x :=
  decAt_of c h 1 _ x [] (by rw [opt_some, List.append_nil]; rfl)

/-- The presence bit of an option word. -/
theorem opt_head {X : Type} (c : BitCode X) (x : Option X) :
    (word (option c) x).headD false = x.isSome :=
  HonestQPTFrame.isSomeWord c x

/-! ## Two-bit tags -/

theorem tagWord_eq4 : ∀ i j : Fin 4, decide (tagWord i = tagWord j) = decide (i = j) := by decide

theorem tagWord_eq3 : ∀ i j : Fin 3, decide (tagWord i = tagWord j) = decide (i = j) := by decide

theorem tagWord_length3 (i : Fin 3) : (tagWord i).length = 2 := List.length_ofFn

theorem take_tag (t rest : List Bool) (ht : t.length = 2) : (t ++ rest).take 2 = t :=
  List.take_left' ht

theorem slice_tag (t rest : List Bool) (ht : t.length = 2) : slice (t ++ rest) 0 2 = t := by
  simp only [slice, List.drop_zero]
  exact List.take_left' ht

/-! ## Mailboxes -/

/-- The tag of a message. -/
def msgIx {k : ℕ} (m : (shape k).Message) : Fin 4 := (Wire.messageEquiv k m).1

/-- The padding after a message payload of tag `j`. -/
abbrev msgPad (k : ℕ) (j : Fin 4) : ℕ :=
  maxWidth (fun k => Wire.messageFields k) k - (Wire.messageFields k j).width

/-- The mailbox word of a message with tag `j` and payload word `pw`. -/
def mailWord (k : ℕ) (j : Fin 4) (pw : List Bool) : List Bool :=
  true :: (tagWord j ++ pw ++ List.replicate (msgPad k j) false)

theorem mail_tagged (k : ℕ) (j : Fin 4) (x : Wire.MessageField k j) :
    word (Wire.realReply k) (some ((Wire.messageEquiv k).symm ⟨j, x⟩)) =
      mailWord k j (word (Wire.messageFields k j) x) := by
  rw [Wire.realReply, opt_some, mailWord]
  congr 1
  change word (BitCode.tagged (Wire.messageFields k))
    (Wire.messageEquiv k ((Wire.messageEquiv k).symm ⟨j, x⟩)) = _
  rw [Equiv.apply_symm_apply]
  exact word_tagged (A := fun k => Wire.messageFields k) k j x

theorem mail_keys (k : ℕ) (x : (shape k).First) :
    word (Wire.realReply k) (some (.keys x)) = mailWord k 0 (word (Wire.first k) x) :=
  mail_tagged k 0 x

theorem mail_response (k : ℕ) (x : (shape k).Response) :
    word (Wire.realReply k) (some (.response x)) = mailWord k 1 (word (Wire.response k) x) :=
  mail_tagged k 1 x

theorem mail_correction (k : ℕ) (x : Correction (batch k)) :
    word (Wire.realReply k) (some (.correction x)) =
      mailWord k 2 (word (flight5 (batch k) (Wire.fields k)) x) :=
  mail_tagged k 2 x

theorem mail_payload (k : ℕ) (x : Payload (batch k)) :
    word (Wire.realReply k) (some (.payload x)) =
      mailWord k 3 (word (flight6 (batch k) (Wire.fields k)) x) :=
  mail_tagged k 3 x

theorem mail_none (k : ℕ) :
    word (Wire.realReply k) none = List.replicate (Wire.realReply k).width false :=
  Wire.realReply_default k

theorem mail_drop (k : ℕ) (j : Fin 4) (pw : List Bool) :
    (mailWord k j pw).drop 3 = pw ++ List.replicate (msgPad k j) false := by
  rw [mailWord, show (3 : ℕ) = 2 + 1 from rfl, List.drop_succ_cons, List.append_assoc,
    List.drop_left' (State.tagWord_length j)]

/-- The mailbox word holds a message with tag `j`. -/
def mailIs (j : Fin 4) (w : List Bool) : Bool :=
  w.headD false && decide (slice w 1 2 = tagWord j)

theorem mailIs_word (k : ℕ) (j : Fin 4) (x : Option (shape k).Message) :
    mailIs j (word (Wire.realReply k) x) = x.any (fun m => decide (msgIx m = j)) := by
  cases x with
  | none =>
    rw [mail_none, Wire.realReply_width, Nat.add_comm, List.replicate_succ]
    rfl
  | some m =>
    obtain ⟨⟨j', y⟩, rfl⟩ := (Wire.messageEquiv k).symm.surjective m
    rw [mail_tagged, mailIs, mailWord]
    have hs : slice (true :: (tagWord j' ++ word (Wire.messageFields k j') y ++
        List.replicate (msgPad k j') false)) 1 2 = tagWord j' := by
      simp only [slice, List.drop_succ_cons, List.drop_zero, List.append_assoc]
      exact List.take_left' (State.tagWord_length j')
    rw [hs, tagWord_eq4]
    simp [msgIx]

/-- The first message of a mailbox, read with the full first-message code. -/
def keysOf (k : ℕ) (x : Option (shape k).Message) : (shape k).First :=
  decAt (Wire.first k) (Wire.full_first k) 3 (word (Wire.realReply k) x)

/-- The response of a mailbox. -/
def responseOf (k : ℕ) (x : Option (shape k).Message) : (shape k).Response :=
  decAt (Wire.response k) (Wire.full_response k) 3 (word (Wire.realReply k) x)

/-- The correction of a mailbox. -/
def corrOf (k : ℕ) (x : Option (shape k).Message) : Correction (batch k) :=
  decAt (flight5 (batch k) (Wire.fields k)) (Wire.full_flight5 k) 3 (word (Wire.realReply k) x)

/-- The payload of a mailbox. -/
def payOf (k : ℕ) (x : Option (shape k).Message) : Payload (batch k) :=
  decAt (flight6 (batch k) (Wire.fields k)) (Wire.full_flight6 k) 3 (word (Wire.realReply k) x)

theorem keysOf_keys (k : ℕ) (y : (shape k).First) : keysOf k (some (.keys y)) = y :=
  decAt_of _ _ _ _ y _ (by rw [mail_keys, mail_drop])

theorem responseOf_response (k : ℕ) (y : (shape k).Response) :
    responseOf k (some (.response y)) = y :=
  decAt_of _ _ _ _ y _ (by rw [mail_response, mail_drop])

theorem corrOf_correction (k : ℕ) (y : Correction (batch k)) :
    corrOf k (some (.correction y)) = y :=
  decAt_of _ _ _ _ y _ (by rw [mail_correction, mail_drop])

theorem payOf_payload (k : ℕ) (y : Payload (batch k)) : payOf k (some (.payload y)) = y :=
  decAt_of _ _ _ _ y _ (by rw [mail_payload, mail_drop])

/-! ## Phases -/

/-- The phase word with tag `j` and payload word `pw`. -/
abbrev phaseW (k : ℕ) (j : Fin 4) (pw : List Bool) : List Bool :=
  tagWord j ++ pw ++ List.replicate (State.phasePayload k - (State.phaseFields k j).width) false

theorem phase_tagged (k : ℕ) (j : Fin 4) (x : State.PhaseField k j) :
    word (State.phase k) ((State.phaseEquiv k).symm ⟨j, x⟩) =
      phaseW k j (word (State.phaseFields k j) x) := by
  change word (BitCode.tagged (State.phaseFields k))
    (State.phaseEquiv k ((State.phaseEquiv k).symm ⟨j, x⟩)) = _
  rw [Equiv.apply_symm_apply]
  exact word_tagged (A := fun k => State.phaseFields k) k j x

theorem phase_checking (k : ℕ) (d : BitVec (batch k).wb) :
    word (State.phase k) (.checking d) = phaseW k 1 (word (bvCode (batch k).wb) d) :=
  phase_tagged k 1 d

theorem phase_waiting (k : ℕ) (x : (batch k).Row → (batch k).L) :
    word (State.phase k) (.waiting x) = phaseW k 2 (word ((bitsCode (label k)).pi (rawRows k)) x) :=
  phase_tagged k 2 x

theorem phase_done (k : ℕ) (v : OTOutput (batch k).Output) :
    word (State.phase k) (.done v) = phaseW k 3 (word (State.otOutput k) v) :=
  phase_tagged k 3 v

theorem otOutput_delivered (k : ℕ) (r : (batch k).Output) :
    word (State.otOutput k) (.delivered r) = true :: word (output (batch k) (Wire.fields k)) r :=
  opt_some _ r

theorem otOutput_aborted (k : ℕ) :
    word (State.otOutput k) .aborted =
      List.replicate (1 + (output (batch k) (Wire.fields k)).width) false :=
  option_none_word _

theorem phaseW_drop (k : ℕ) (j : Fin 4) (pw : List Bool) :
    (phaseW k j pw).drop 2 =
      pw ++ List.replicate (State.phasePayload k - (State.phaseFields k j).width) false := by
  rw [phaseW, List.append_assoc, List.drop_left' (State.tagWord_length j)]

/-- The phase word has tag `j`. -/
def phaseIs (j : Fin 4) (w : List Bool) : Bool := decide (slice w 0 2 = tagWord j)

theorem phaseIs_word (k : ℕ) (j : Fin 4) (p : Phase (batch k)) :
    phaseIs j (word (State.phase k) p) = decide (State.phaseIndex p = j) := by
  rw [phaseIs, State.phase_tag, tagWord_eq4]

/-- The digest of a phase word. -/
def digestOf (k : ℕ) (p : Phase (batch k)) : BitVec (batch k).wb :=
  decAt (bvCode (batch k).wb) (bvCode_full _) 2 (word (State.phase k) p)

/-- The labels of a phase word. -/
def labelsOf (k : ℕ) (p : Phase (batch k)) : (batch k).Row → (batch k).L :=
  decAt ((bitsCode (label k)).pi (rawRows k)) (Wire.full_pi (Wire.full_bits _) _) 2
    (word (State.phase k) p)

theorem digestOf_checking (k : ℕ) (d : BitVec (batch k).wb) : digestOf k (.checking d) = d :=
  decAt_of _ _ _ _ d _ (by rw [phase_checking, phaseW_drop])

theorem labelsOf_waiting (k : ℕ) (x : (batch k).Row → (batch k).L) :
    labelsOf k (.waiting x) = x :=
  decAt_of _ _ _ _ x _ (by rw [phase_waiting, phaseW_drop]; rfl)

/-! ## Schedules -/

/-- The padding after a schedule payload of tag `j`. -/
abbrev schedPad (k : ℕ) (j : Fin 3) : ℕ :=
  maxWidth (fun k => Wire.scheduleFields k) k - (Wire.scheduleFields k j).width

theorem sched_tagged (k : ℕ) (j : Fin 3) (x : Wire.ScheduleField k j) :
    word (Wire.schedule k) ((Wire.scheduleEquiv k).symm ⟨j, x⟩) =
      tagWord j ++ word (Wire.scheduleFields k j) x ++ List.replicate (schedPad k j) false := by
  change word (BitCode.tagged (Wire.scheduleFields k))
    (Wire.scheduleEquiv k ((Wire.scheduleEquiv k).symm ⟨j, x⟩)) = _
  rw [Equiv.apply_symm_apply]
  exact word_tagged (A := fun k => Wire.scheduleFields k) k j x

theorem partyIndex_word (i : Fin 2) : word partyIndex i = [decide (i = 1)] := by
  fin_cases i <;> decide

theorem sched_read (k : ℕ) (i : Fin 2) :
    word (Wire.schedule k) (.read i) =
      tagWord (0 : Fin 3) ++ (decide (i = 1) :: List.replicate (schedPad k 0) false) := by
  rw [← List.singleton_append, ← List.append_assoc, ← partyIndex_word]
  exact sched_tagged k 0 i

theorem sched_deliver (k : ℕ) (i : Fin 2) :
    word (Wire.schedule k) (.deliver i) =
      tagWord (1 : Fin 3) ++ (decide (i = 1) :: List.replicate (schedPad k 1) false) := by
  rw [← List.singleton_append, ← List.append_assoc, ← partyIndex_word]
  exact sched_tagged k 1 i

theorem sched_inject (k : ℕ) (i : Fin 2) (m : (shape k).Message) :
    word (Wire.schedule k) (.inject i m) =
      tagWord (2 : Fin 3) ++
        (decide (i = 1) :: (word (Wire.message k) m ++ List.replicate (schedPad k 2) false)) := by
  have h := sched_tagged k 2 (i, m)
  change word (Wire.schedule k) (.inject i m) = _ at h
  rw [h]
  change tagWord (2 : Fin 3) ++ word (partyIndex.prod (Wire.message k)) (i, m) ++ _ = _
  rw [word_prod, partyIndex_word]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The schedule word has tag `j` (`read`, `deliver`, `inject`). -/
def schedIs (j : Fin 3) (w : List Bool) : Bool := decide (w.take 2 = tagWord j)

/-- The party bit of a schedule word (`true` for party `1`). -/
def schedBit (w : List Bool) : Bool := w.getD 2 false

/-- The injected message word of a schedule word. -/
def schedMsg (k : ℕ) (w : List Bool) : List Bool := (w.drop 3).take (Wire.message k).width

theorem schedIs_tag (j j' : Fin 3) (b : Bool) (rest : List Bool) :
    schedIs j (tagWord j' ++ (b :: rest)) = decide (j' = j) := by
  rw [schedIs, take_tag _ _ (tagWord_length3 j'), tagWord_eq3]

theorem schedBit_tag (j : Fin 3) (b : Bool) (rest : List Bool) :
    schedBit (tagWord j ++ (b :: rest)) = b := by
  rw [schedBit, List.getD_eq_getElem _ _ (by simp),
    List.getElem_append_right (by simp)]
  simp

theorem drop3_tag (t : List Bool) (b : Bool) (rest : List Bool) (ht : t.length = 2) :
    (t ++ b :: rest).drop 3 = rest := by
  rw [show (3 : ℕ) = t.length + 1 by omega, ← List.drop_drop, List.drop_left, List.drop_one,
    List.tail_cons]

theorem schedMsg_inject (k : ℕ) (i : Fin 2) (m : (shape k).Message) :
    schedMsg k (word (Wire.schedule k) (.inject i m)) = word (Wire.message k) m := by
  rw [sched_inject, schedMsg, drop3_tag _ _ _ (tagWord_length3 2)]
  exact List.take_left' (length_word _ _)

/-! ## Memory slots -/

/-- Read a memory slot from a memory word at parameter `k`. -/
abbrev rd {G : ℕ → Type} (s : Slot memoryCode G) (k : ℕ) (w : List Bool) : List Bool :=
  slice w (s.off k) (s.field k).width

/-- Write a memory slot of a memory word at parameter `k`. -/
abbrev wr {G : ℕ → Type} (s : Slot memoryCode G) (k : ℕ) (w v : List Bool) : List Bool :=
  put w (s.off k) (s.field k).width v

theorem rd_word {G : ℕ → Type} (s : Slot memoryCode G) (k : ℕ) (m : (shape k).Memory) :
    rd s k (word (memoryCode k) m) = word (s.field k) (s.get k m) := s.slice_word k m

theorem wr_word {G : ℕ → Type} (s : Slot memoryCode G) (k : ℕ) (m : (shape k).Memory) (v : G k) :
    wr s k (word (memoryCode k) m) (word (s.field k) v) = word (memoryCode k) (s.set k m v) :=
  s.put_word k m v

end QromOT.BatchOT.Grouped.Lattice.Certified.NetworkAux
