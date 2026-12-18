import QromOT.Grouped.Certified.Controller.SenderAux.Ideal
import QromOT.Grouped.Certified.Controller.ReceiverAux.Words

/-! # X3h2: the routing of the corrupt-sender branch, typed and on words

`Sim.single {0} q m` (`Grouped/Controller.lean`) has two leaves (`single0_eq`): the sender
simulation `Sim.sender (started q) (smem q m)` when `runs q` (delivery to the honest receiver, or
an injection by the corrupt sender, stored by `smem`), otherwise `pure (out q m, m)` (X3h1's
mailbox reply). `Sim.sender b m` has four leaves (`sender_eq`):

* `startLeaf m` when `b` and the stage is `start` (public keys, programming batch, first digest);
* `checkLeaf m d R` when the stage is `check d` and the mailbox holds a response `R` (status,
  inspection, abort or correction);
* `payLeaf m x δ Y` when the stage is `deliver x δ` and the mailbox holds a payload `Y`
  (unmasking, `send`);
* otherwise `pure (none, m)`.

The stage payloads are read back with the full codes (`digOf`, `labOf`, `delOf`). Every test, the
memory update and the posts are word functions of the schedule word and the memory word (`runsW`,
`startedW`, `smemW`, `isStartW`, `isRespW`, `isPayW`, `keysPostW`, `corrPostW`, `doneNoneW`),
exact on canonical words (`*_word`) and polynomial time (`*_lift`). The correction word of
`Tape.u` is the concatenation of the `simRMatrix` and `simCorrection` slot words (`uW_word`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (flight5 flight6 output option choice pairs)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord word_prod length_word)
open SimState (simMemoryCode stage stageIndex stagePayload stageFields deliverCode deliverLabels
  simStage simFromSender simFromReceiver simK simZ simKeys simRMatrix simCorrection)
open NetworkAux (mailWord mailIs phaseIs schedIs schedBit schedMsg responseOf payOf msgIx decAt)
open CtrlReceiver (out rdS wrS st_slice fs_slice fr_slice st_put fs_put fr_put stageIs_word
  checkW checkW_word doneW doneW_word rdS_lift wrS_lift stagePad_lift)

/-! ## Typed routing -/

section Typed
variable {k : ℕ}

/-- The sender simulation runs: delivery to the honest receiver, or injection by the sender. -/
def runs : (shape k).Schedule → Bool
  | .deliver i => decide (i = 1)
  | .inject i _ => decide (i = 0)
  | .read _ => false

/-- The start flag of the sender simulation: set on delivery. -/
def started : (shape k).Schedule → Bool
  | .deliver _ => true
  | _ => false

/-- The memory the sender simulation starts from: an injected message is stored. -/
def smem (q : (shape k).Schedule) (m : Sim.Memory (shape k)) : Sim.Memory (shape k) :=
  match q with
  | .inject _ msg => {m with fromSender := some msg}
  | _ => m

theorem single0_eq (q : (shape k).Schedule) (m : Sim.Memory (shape k)) :
    Sim.single {0} q m = if runs q then Sim.sender (started q) (smem q m) else pure (out q m, m) := by
  rcases q with i | i | ⟨i, msg⟩ <;> fin_cases i <;>
    simp [Sim.single, runs, started, smem, CtrlReceiver.out]

/-- The stage is `start`. -/
def isStart (m : Sim.Memory (shape k)) : Bool := decide (stageIndex m.stage = 0)

/-- The stage is `check` and the mailbox holds a response. -/
def isResp (m : Sim.Memory (shape k)) : Bool :=
  decide (stageIndex m.stage = 1) && m.fromSender.any (fun y => decide (msgIx y = 1))

/-- The stage is `deliver` and the mailbox holds a payload. -/
def isPay (m : Sim.Memory (shape k)) : Bool :=
  decide (stageIndex m.stage = 2) && m.fromSender.any (fun y => decide (msgIx y = 3))

/-- The digest of a `check` stage. -/
def digOf (k : ℕ) (s : Sim.Stage (shape k)) : BitVec (batch k).wb :=
  decAt (bvCode (batch k).wb) (bvCode_full _) 2 (word (stage k) s)

/-- The labels of a `deliver` stage. -/
def labOf (k : ℕ) (s : Sim.Stage (shape k)) : (shape k).G × (shape k).I → (batch k).L :=
  decAt (deliverLabels k) (SimState.full_deliverLabels k) 2 (word (stage k) s)

/-- The label difference of a `deliver` stage. -/
def delOf (k : ℕ) (s : Sim.Stage (shape k)) : (batch k).L :=
  decAt (bitsCode (label k)) (Wire.full_bits _) (2 + (deliverLabels k).width) (word (stage k) s)

theorem digOf_check (d : BitVec (batch k).wb) : digOf k (.check d) = d :=
  NetworkAux.decAt_of _ _ _ _ d _ (by
    rw [SimState.stage_word, List.append_assoc]
    exact List.drop_left' (State.tagWord_length _))

theorem labOf_deliver (x : (shape k).G × (shape k).I → (batch k).L) (δ : (batch k).L) :
    labOf k (.deliver x δ) = x :=
  NetworkAux.decAt_of _ _ _ _ x _ (by
    rw [SimState.stage_word, List.append_assoc, List.drop_left' (State.tagWord_length _)]
    change word ((deliverLabels k).prod (bitsCode (label k))) (x, δ) ++ _ = _
    rw [word_prod, List.append_assoc])

theorem delOf_deliver (x : (shape k).G × (shape k).I → (batch k).L) (δ : (batch k).L) :
    delOf k (.deliver x δ) = δ :=
  NetworkAux.decAt_of _ _ _ _ δ _ (by
    rw [SimState.stage_word, List.append_assoc, ← List.drop_drop,
      List.drop_left' (State.tagWord_length _)]
    change (word ((deliverLabels k).prod (bitsCode (label k))) (x, δ) ++ _).drop _ = _
    rw [word_prod, List.append_assoc, List.drop_left' (length_word _ _)]
    rfl)

/-- The start leaf after the public keys: programming batch, first digest, keys message. -/
def startCont (m : Sim.Memory (shape k)) (K : (shape k).Keys) :
    Sim.Code (shape k) (Sim.Result (shape k)) := do
  Sim.submit (Encoding.writes m.tape.k m.tape.z K)
  let d ← Sim.read (Reads.fetch (shape k) .first m.tape.k)
  return (some (.keys m.tape.k), {m with stage := .check d, fromReceiver := some (.keys m.tape.k)})

/-- The start leaf. -/
def startLeaf (m : Sim.Memory (shape k)) : Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.read (Reads.publicKeys m.tape.keys) >>= startCont m

/-- The check leaf after the inspection: abort, or the correction message. -/
def inspCont (m : Sim.Memory (shape k)) :
    Option (((shape k).G × (shape k).I → (batch k).L) × (batch k).L) →
      Sim.Code (shape k) (Sim.Result (shape k))
  | none => do
    Sim.signal .abort
    return (none, {m with stage := .done})
  | some (x, δ) =>
    pure (some (.correction m.tape.u),
      {m with stage := .deliver x δ, fromReceiver := some (.correction m.tape.u)})

/-- The check leaf after the status. -/
def checkYes (m : Sim.Memory (shape k)) (d : BitVec (batch k).wb) (R : (shape k).Response) :
    Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.read (Reads.inspect m.tape.keys m.tape.r d R) >>= inspCont m

/-- The check leaf. -/
def checkLeaf (m : Sim.Memory (shape k)) (d : BitVec (batch k).wb) (R : (shape k).Response) :
    Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.status >>= fun st => if st.2 = true then checkYes m d R else pure (none, m)

/-- The delivery leaf after the unmasking: `send`, stage `done`. -/
def payCont (m : Sim.Memory (shape k)) (offer : (batch k).Pairs) :
    Sim.Code (shape k) (Sim.Result (shape k)) := do
  Sim.send offer
  return (none, {m with stage := .done})

/-- The delivery leaf. -/
def payLeaf (m : Sim.Memory (shape k)) (x : (shape k).G × (shape k).I → (batch k).L)
    (δ : (batch k).L) (Y : Payload (batch k)) : Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.read (Reads.unmask m.tape.u x δ Y) >>= payCont m

theorem sender_check (b : Bool) (t : Sim.Tape (shape k)) (d : BitVec (batch k).wb)
    (R : (shape k).Response) (fr : Option (shape k).Message) :
    Sim.sender b ⟨t, .check d, some (.response R), fr⟩ =
      checkLeaf ⟨t, .check d, some (.response R), fr⟩ d R := by
  cases b <;>
  · unfold Sim.sender checkLeaf checkYes
    dsimp only
    congr 1
    funext st
    split
    · congr 1
      funext o
      rcases o with _ | ⟨x, δ⟩ <;> rfl
    · rfl

theorem sender_eq (b : Bool) (m : Sim.Memory (shape k)) :
    Sim.sender b m = if b && isStart m then startLeaf m else
      if isResp m then checkLeaf m (digOf k m.stage) (responseOf k m.fromSender) else
        if isPay m then payLeaf m (labOf k m.stage) (delOf k m.stage) (payOf k m.fromSender)
        else pure (none, m) := by
  obtain ⟨t, st, fs, fr⟩ := m
  cases b <;> rcases fs with _ | (y | y | y | y) <;> cases st
  all_goals first
    | rfl
    | (simp only [digOf_check, NetworkAux.responseOf_response]; rw [sender_check]; rfl)
    | (simp only [labOf_deliver, delOf_deliver, NetworkAux.payOf_payload]; rfl)

end Typed

/-! ## Words -/

/-- `runs` on the schedule word. -/
def runsW (qw : List Bool) : Bool := (schedIs 1 qw && schedBit qw) || (schedIs 2 qw && !schedBit qw)

/-- `started` on the schedule word. -/
def startedW (qw : List Bool) : Bool := schedIs 1 qw

/-- `smem` on the schedule and memory words. -/
def smemW (k : ℕ) (qw mw : List Bool) : List Bool :=
  if schedIs 2 qw then wrS simFromSender k mw (true :: schedMsg k qw) else mw

/-- `isStart` on the memory word. -/
def isStartW (k : ℕ) (mw : List Bool) : Bool := phaseIs 0 (rdS simStage k mw)

/-- `isResp` on the memory word. -/
def isRespW (k : ℕ) (mw : List Bool) : Bool :=
  phaseIs 1 (rdS simStage k mw) && mailIs 1 (rdS simFromSender k mw)

/-- `isPay` on the memory word. -/
def isPayW (k : ℕ) (mw : List Bool) : Bool :=
  phaseIs 2 (rdS simStage k mw) && mailIs 3 (rdS simFromSender k mw)

/-- The word of `Tape.u`: the matrix slot, then the correction slot. -/
def uW (k : ℕ) (mw : List Bool) : List Bool := rdS simRMatrix k mw ++ rdS simCorrection k mw

/-- The stage word of `deliver x δ` from the word of `(x, δ)`. -/
def delivW (k : ℕ) (pw : List Bool) : List Bool :=
  tagWord (2 : Fin 4) ++ pw ++ List.replicate (stagePayload k - (stageFields k 2).width) false

/-- The output of the start leaf from the memory word and the digest word. -/
def keysPostW (k : ℕ) (mw dw : List Bool) : List Bool :=
  mailWord k 0 (rdS simK k mw) ++
    wrS simFromReceiver k (wrS simStage k mw (checkW k dw)) (mailWord k 0 (rdS simK k mw))

/-- The output of the check leaf on a passing inspection, from the memory word and the word of
`(x, δ)`. -/
def corrPostW (k : ℕ) (mw pw : List Bool) : List Bool :=
  mailWord k 2 (uW k mw) ++
    wrS simFromReceiver k (wrS simStage k mw (delivW k pw)) (mailWord k 2 (uW k mw))

/-- The output `(none, {m with stage := .done})`. -/
def doneNoneW (k : ℕ) (mw : List Bool) : List Bool :=
  List.replicate (Wire.realReply k).width false ++ wrS simStage k mw (doneW k)

/-! ## Exactness -/

section Exact
variable {k : ℕ} (m : Sim.Memory (shape k))

omit m in
theorem flatten_singletons {X : Type} : ∀ {j : ℕ} (f : Fin j → X),
    (List.ofFn fun t => [f t]).flatten = List.ofFn f
  | 0, _ => rfl
  | _ + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, flatten_singletons]
    rfl

omit m in
theorem bits_choice (v : (batch k).Choice) :
    word (bitsCode (n k)) v = word (choice (batch k)) v := by
  rw [LayoutKernel.word_bits, word_pi]
  simp only [LinearWord.word_zmod2]
  exact (flatten_singletons _).symm

theorem uW_word : uW k (word (simMemoryCode k) m) = word (flight5 (batch k) (Wire.fields k)) m.tape.u := by
  have h1 : rdS simRMatrix k (word (simMemoryCode k) m) = word (gridCode (n k) (n k)) m.tape.r.matrix :=
    simRMatrix.slice_word k m
  have h2 : rdS simCorrection k (word (simMemoryCode k) m) = word (bitsCode (n k)) m.tape.correction :=
    simCorrection.slice_word k m
  rw [uW, h1, h2, bits_choice, PayloadAux.corr_word]
  rfl

theorem isStartW_word : isStartW k (word (simMemoryCode k) m) = isStart m := by
  rw [isStartW, st_slice, stageIs_word]
  rfl

theorem isRespW_word : isRespW k (word (simMemoryCode k) m) = isResp m := by
  rw [isRespW, st_slice, fs_slice, stageIs_word, NetworkAux.mailIs_word]
  rfl

theorem isPayW_word : isPayW k (word (simMemoryCode k) m) = isPay m := by
  rw [isPayW, st_slice, fs_slice, stageIs_word, NetworkAux.mailIs_word]
  rfl

theorem delivW_word (x : (shape k).G × (shape k).I → (batch k).L) (δ : (batch k).L) :
    delivW k (word (deliverCode k) (x, δ)) = word (stage k) (.deliver x δ) := by
  rw [SimState.stage_word]
  rfl

theorem runsW_word (q : (shape k).Schedule) : runsW (word (Wire.schedule k) q) = runs q := by
  rcases q with i | i | ⟨i, msg⟩ <;>
    simp only [NetworkAux.sched_deliver, NetworkAux.sched_read, NetworkAux.sched_inject, runsW,
      NetworkAux.schedIs_tag, NetworkAux.schedBit_tag] <;>
    fin_cases i <;> rfl

theorem startedW_word (q : (shape k).Schedule) : startedW (word (Wire.schedule k) q) = started q := by
  rcases q with i | i | ⟨i, msg⟩ <;>
    simp only [NetworkAux.sched_deliver, NetworkAux.sched_read, NetworkAux.sched_inject, startedW,
      NetworkAux.schedIs_tag] <;> rfl

theorem smemW_word (q : (shape k).Schedule) :
    smemW k (word (Wire.schedule k) q) (word (simMemoryCode k) m) =
      word (simMemoryCode k) (smem q m) := by
  rcases q with i | i | ⟨i, msg⟩
  · simp only [NetworkAux.sched_deliver, smemW, NetworkAux.schedIs_tag]
    rfl
  · simp only [NetworkAux.sched_read, smemW, NetworkAux.schedIs_tag]
    rfl
  · rw [smemW, NetworkAux.schedMsg_inject, NetworkAux.mail_some]
    simp only [NetworkAux.sched_inject, NetworkAux.schedIs_tag, decide_true, ite_true]
    exact fs_put m (some msg)

theorem keysPostW_word (d : BitVec (batch k).wb) :
    keysPostW k (word (simMemoryCode k) m) (word (bvCode (batch k).wb) d) =
      word ((Wire.realReply k).prod (simMemoryCode k))
        (some (.keys m.tape.k), {m with stage := .check d, fromReceiver := some (.keys m.tape.k)}) := by
  have h1 : rdS simK k (word (simMemoryCode k) m) = word (Wire.first k) m.tape.k :=
    simK.slice_word k m
  rw [keysPostW, h1, checkW_word, st_put, ← NetworkAux.mail_keys, fr_put, word_prod]

theorem corrPostW_word (x : (shape k).G × (shape k).I → (batch k).L) (δ : (batch k).L) :
    corrPostW k (word (simMemoryCode k) m) (word (deliverCode k) (x, δ)) =
      word ((Wire.realReply k).prod (simMemoryCode k))
        (some (.correction m.tape.u),
          {m with stage := .deliver x δ, fromReceiver := some (.correction m.tape.u)}) := by
  rw [corrPostW, uW_word, delivW_word, st_put, ← NetworkAux.mail_correction, fr_put, word_prod]

theorem doneNoneW_word :
    doneNoneW k (word (simMemoryCode k) m) =
      word ((Wire.realReply k).prod (simMemoryCode k)) (none, {m with stage := .done}) := by
  rw [doneNoneW, doneW_word, st_put, word_prod, NetworkAux.mail_none]

theorem dig_slice :
    word (bvCode (batch k).wb) (decAt (bvCode (batch k).wb) (bvCode_full _) 2
      (rdS simStage k (word (simMemoryCode k) m))) = word (bvCode (batch k).wb) (digOf k m.stage) := by
  rw [st_slice]
  rfl

end Exact

/-! ## Polynomial time -/

section Lift
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} (hk : ComputableInPolyTime k e encUnary)
  {qw mw : I → List Bool} (hq : ComputableInPolyTime qw e encBits)
  (hmw : ComputableInPolyTime mw e encBits)

include hk hmw

omit hk hmw in
include hq in
theorem runsW_lift : ComputableInPolyTime (fun x => runsW (qw x)) e encBool :=
  ((NetworkAux.schedIs_lift hq 1).bool_and' (NetworkAux.schedBit_lift hq)).bool_or'
    ((NetworkAux.schedIs_lift hq 2).bool_and' (bool_not.comp (NetworkAux.schedBit_lift hq)))

omit hk hmw in
include hq in
theorem startedW_lift : ComputableInPolyTime (fun x => startedW (qw x)) e encBool :=
  NetworkAux.schedIs_lift hq 1

include hq in
theorem smemW_lift : ComputableInPolyTime (fun x => smemW (k x) (qw x) (mw x)) e encBits := by
  have hmsg : ComputableInPolyTime (fun x => true :: schedMsg (k x) (qw x)) e encBits :=
    (bitsAppend (const [true]) (bitsTakeWithInput (bitsDropWithInput hq (const 3))
      (Wire.width_message.comp hk))).of_enc_eq fun _ => rfl
  exact (NetworkAux.schedIs_lift hq 2).ite (wrS_lift hk hmw simFromSender hmsg) hmw

theorem isStartW_lift : ComputableInPolyTime (fun x => isStartW (k x) (mw x)) e encBool :=
  NetworkAux.phaseIs_lift 0 (rdS_lift hk hmw simStage)

theorem isRespW_lift : ComputableInPolyTime (fun x => isRespW (k x) (mw x)) e encBool :=
  (NetworkAux.phaseIs_lift 1 (rdS_lift hk hmw simStage)).bool_and'
    (NetworkAux.mailIs_lift 1 (rdS_lift hk hmw simFromSender))

theorem isPayW_lift : ComputableInPolyTime (fun x => isPayW (k x) (mw x)) e encBool :=
  (NetworkAux.phaseIs_lift 2 (rdS_lift hk hmw simStage)).bool_and'
    (NetworkAux.mailIs_lift 3 (rdS_lift hk hmw simFromSender))

theorem uW_lift : ComputableInPolyTime (fun x => uW (k x) (mw x)) e encBits :=
  bitsAppend (rdS_lift hk hmw simRMatrix) (rdS_lift hk hmw simCorrection)

omit hmw in
theorem delivW_lift {pw : I → List Bool} (hp : ComputableInPolyTime pw e encBits) :
    ComputableInPolyTime (fun x => delivW (k x) (pw x)) e encBits :=
  bitsAppend (bitsAppend (const (tagWord (2 : Fin 4))) hp)
    ((bitsReplicate false).comp (stagePad_lift hk 2))

theorem keysPostW_lift {dw : I → List Bool} (hd : ComputableInPolyTime dw e encBits) :
    ComputableInPolyTime (fun x => keysPostW (k x) (mw x) (dw x)) e encBits := by
  have hrep := NetworkAux.mailWord_lift hk 0 (rdS_lift hk hmw simK)
  have hc := bitsAppend (bitsAppend (const (tagWord (1 : Fin 4))) hd)
    ((bitsReplicate false).comp (stagePad_lift hk 1))
  exact bitsAppend hrep (wrS_lift hk (wrS_lift hk hmw simStage hc) simFromReceiver hrep)

theorem corrPostW_lift {pw : I → List Bool} (hp : ComputableInPolyTime pw e encBits) :
    ComputableInPolyTime (fun x => corrPostW (k x) (mw x) (pw x)) e encBits := by
  have hrep := NetworkAux.mailWord_lift hk 2 (uW_lift hk hmw)
  exact bitsAppend hrep
    (wrS_lift hk (wrS_lift hk hmw simStage (delivW_lift hk hp)) simFromReceiver hrep)

theorem doneNoneW_lift : ComputableInPolyTime (fun x => doneNoneW (k x) (mw x)) e encBits := by
  have hd := bitsAppend (const (tagWord (3 : Fin 4) ++ []))
    ((bitsReplicate false).comp (stagePad_lift hk 3))
  exact bitsAppend (NetworkAux.mailNone_lift hk) (wrS_lift hk hmw simStage hd)

theorem digW_lift : ComputableInPolyTime (fun x => word (bvCode (batch (k x)).wb)
    (decAt (bvCode (batch (k x)).wb) (bvCode_full _) 2 (rdS simStage (k x) (mw x)))) e encBits :=
  NetworkAux.decAt_lift (fun x => bvCode (batch (k x)).wb) (fun _ => bvCode_full _)
    (Sample.bv_width.comp hk) (const 2) (rdS_lift hk hmw simStage)

end Lift

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
