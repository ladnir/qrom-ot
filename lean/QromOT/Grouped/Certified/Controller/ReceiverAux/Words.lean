import QromOT.Grouped.Certified.Controller.ReceiverAux.Ideal
import QromOT.Grouped.Certified.Controller.StateAux.MemorySlots

/-! # X3h1: the routing of the corrupt-receiver branch, typed and on words

`Sim.single {1} q m` (`Grouped/Controller.lean`) has two leaves (`single1_eq`): the receiver
simulation `Sim.receiver (rmem q m)` when `runs q` (delivery to the honest sender, or an injection
by the corrupt receiver, stored by `rmem`), otherwise `pure (out q m, m)` (the mailbox on `read`).
`Sim.receiver m` has three leaves (`receiver_eq`): the keys leaf `keysLeaf m` (`isKeys m`), the
correction leaf `Sim.receiverLast m (corrOf k m.fromReceiver)` (`isCorr m`), otherwise
`pure (none, m)`.

Every test, the memory update, the reply and the posts are word functions of the schedule word and
the memory word (`runsW`, `rmemW`, `outW`, `isKeysW`, `isCorrW`, `keysPostW`, `donePostW`,
`noneW`), exact on canonical words (`*_word`) and polynomial time (`*_lift`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (flight5 flight6 output option)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord word_prod length_word)
open QromOT.BatchOT.Global.HonestQPTFrame (slice put)
open SimState (simMemoryCode stage stageIndex stagePayload stageFields simStage simFromSender
  simFromReceiver simSend simH simTags simPads)
open NetworkAux (mailWord mailIs phaseIs schedIs schedBit schedMsg keysOf corrOf msgIx decAt)

/-! ## Typed routing -/

section Typed
variable {k : ℕ}

/-- The receiver simulation runs: delivery to the honest sender, or injection by the receiver. -/
def runs : (shape k).Schedule → Bool
  | .deliver i => decide (i = 0)
  | .inject i _ => decide (i = 1)
  | .read _ => false

/-- The memory the receiver simulation starts from: an injected message is stored. -/
def rmem (q : (shape k).Schedule) (m : Sim.Memory (shape k)) : Sim.Memory (shape k) :=
  match q with
  | .inject _ msg => {m with fromReceiver := some msg}
  | _ => m

/-- The reply when the receiver simulation does not run: the mailbox on `read`. -/
def out (q : (shape k).Schedule) (m : Sim.Memory (shape k)) : Option (shape k).Message :=
  match q with
  | .read i => if i = 0 then m.fromSender else m.fromReceiver
  | _ => none

theorem single1_eq (q : (shape k).Schedule) (m : Sim.Memory (shape k)) :
    Sim.single {1} q m = if runs q then Sim.receiver (rmem q m) else pure (out q m, m) := by
  rcases q with i | i | ⟨i, msg⟩ <;> fin_cases i <;> simp [Sim.single, runs, rmem, out]

/-- The keys leaf of the receiver simulation is taken. -/
def isKeys (m : Sim.Memory (shape k)) : Bool :=
  decide (stageIndex m.stage = 0) && m.fromReceiver.any (fun y => decide (msgIx y = 0))

/-- The correction leaf of the receiver simulation is taken. -/
def isCorr (m : Sim.Memory (shape k)) : Bool :=
  decide (stageIndex m.stage = 1) && m.fromReceiver.any (fun y => decide (msgIx y = 2))

/-- The keys leaf after the split response: programming batch, response message. -/
def keysCont (m : Sim.Memory (shape k)) (R : (shape k).Response) :
    Sim.Code (shape k) (Sim.Result (shape k)) := do
  Sim.submit [⟨⟨.bind, R.1⟩, m.tape.h⟩]
  return (some (.response R), {m with stage := .check m.tape.h, fromSender := some (.response R)})

/-- The keys leaf: split response, programming batch, response message. -/
def keysLeaf (m : Sim.Memory (shape k)) : Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.read (Reads.split m.tape.s (keysOf k m.fromReceiver) m.tape.h m.tape.tags) >>= keysCont m

/-- The correction leaf after the payload read: payload message, stage `done`. -/
def payCont (m : Sim.Memory (shape k)) (u : Correction (batch k)) (v : (batch k).Output) :
    Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.read (Reads.selectedPayload m.tape.s u m.tape.pads v) >>= fun Y =>
    pure (some (.payload Y), {m with stage := .done, fromSender := some (.payload Y)})

/-- The correction leaf when the sender input is present. -/
def lastYes (m : Sim.Memory (shape k)) (u : Correction (batch k)) :
    Sim.Code (shape k) (Sim.Result (shape k)) :=
  Sim.selected (recover m.tape.s u) >>= payCont m u

theorem receiverLast_eq (m : Sim.Memory (shape k)) (u : Correction (batch k)) :
    Sim.receiverLast m u =
      Sim.status >>= fun st => if st.1 = true then lastYes m u else pure (none, m) := rfl

theorem receiver_eq (m : Sim.Memory (shape k)) :
    Sim.receiver m = if isKeys m then keysLeaf m else
      if isCorr m then Sim.receiverLast m (corrOf k m.fromReceiver) else pure (none, m) := by
  obtain ⟨t, st, fs, fr⟩ := m
  rcases fr with _ | (y | y | y | y) <;> cases st
  all_goals first
    | rfl
    | (simp only [keysLeaf, NetworkAux.keysOf_keys]; rfl)
    | (simp only [NetworkAux.corrOf_correction]; rfl)

end Typed

/-! ## Words -/

/-- A slot of the simulator memory word. -/
abbrev rdS {G : ℕ → Type} (s : State.Slot simMemoryCode G) (k : ℕ) (w : List Bool) : List Bool :=
  slice w (s.off k) (s.field k).width

/-- A slot update of the simulator memory word. -/
abbrev wrS {G : ℕ → Type} (s : State.Slot simMemoryCode G) (k : ℕ) (w v : List Bool) :
    List Bool :=
  put w (s.off k) (s.field k).width v

/-- `runs` on the schedule word. -/
def runsW (qw : List Bool) : Bool := (schedIs 1 qw && !schedBit qw) || (schedIs 2 qw && schedBit qw)

/-- `rmem` on the schedule and memory words. -/
def rmemW (k : ℕ) (qw mw : List Bool) : List Bool :=
  if schedIs 2 qw then wrS simFromReceiver k mw (true :: schedMsg k qw) else mw

/-- `out` on the schedule and memory words. -/
def outW (k : ℕ) (qw mw : List Bool) : List Bool :=
  if schedIs 0 qw then (if schedBit qw then rdS simFromReceiver k mw else rdS simFromSender k mw)
  else List.replicate (Wire.realReply k).width false

/-- `isKeys` on the memory word. -/
def isKeysW (k : ℕ) (mw : List Bool) : Bool :=
  phaseIs 0 (rdS simStage k mw) && mailIs 0 (rdS simFromReceiver k mw)

/-- `isCorr` on the memory word. -/
def isCorrW (k : ℕ) (mw : List Bool) : Bool :=
  phaseIs 1 (rdS simStage k mw) && mailIs 2 (rdS simFromReceiver k mw)

/-- The word of the injected keys. -/
def keysW (k : ℕ) (mw : List Bool) : List Bool :=
  word (Wire.first k) (decAt (Wire.first k) (Wire.full_first k) 3 (rdS simFromReceiver k mw))

/-- The word of the injected correction. -/
def corrW (k : ℕ) (mw : List Bool) : List Bool :=
  word (flight5 (batch k) (Wire.fields k))
    (decAt (flight5 (batch k) (Wire.fields k)) (Wire.full_flight5 k) 3 (rdS simFromReceiver k mw))

/-- The stage word of `check h` from the word of `h`. -/
def checkW (k : ℕ) (hw : List Bool) : List Bool :=
  tagWord (1 : Fin 4) ++ hw ++ List.replicate (stagePayload k - (stageFields k 1).width) false

/-- The stage word of `done`. -/
def doneW (k : ℕ) : List Bool :=
  tagWord (3 : Fin 4) ++ [] ++ List.replicate (stagePayload k - (stageFields k 3).width) false

/-- The output of the keys leaf from the memory word and the response word. -/
def keysPostW (k : ℕ) (mw Rw : List Bool) : List Bool :=
  mailWord k 1 Rw ++
    wrS simFromSender k (wrS simStage k mw (checkW k (rdS simH k mw))) (mailWord k 1 Rw)

/-- The output of the correction leaf from the memory word and the payload word. -/
def donePostW (k : ℕ) (mw Yw : List Bool) : List Bool :=
  mailWord k 3 Yw ++ wrS simFromSender k (wrS simStage k mw (doneW k)) (mailWord k 3 Yw)

/-- The output `(none, m)`. -/
def noneW (k : ℕ) (mw : List Bool) : List Bool :=
  List.replicate (Wire.realReply k).width false ++ mw

/-! ## Exactness -/

section Exact
variable {k : ℕ} (m : Sim.Memory (shape k))

theorem st_slice : rdS simStage k (word (simMemoryCode k) m) = word (stage k) m.stage :=
  simStage.slice_word k m

theorem fr_slice :
    rdS simFromReceiver k (word (simMemoryCode k) m) = word (Wire.realReply k) m.fromReceiver :=
  simFromReceiver.slice_word k m

theorem fs_slice :
    rdS simFromSender k (word (simMemoryCode k) m) = word (Wire.realReply k) m.fromSender :=
  simFromSender.slice_word k m

theorem h_slice : rdS simH k (word (simMemoryCode k) m) = word (bvCode (batch k).wb) m.tape.h :=
  simH.slice_word k m

theorem st_put (s : Sim.Stage (shape k)) :
    wrS simStage k (word (simMemoryCode k) m) (word (stage k) s) =
      word (simMemoryCode k) {m with stage := s} :=
  simStage.put_word k m s

theorem fs_put (v : Option (shape k).Message) :
    wrS simFromSender k (word (simMemoryCode k) m) (word (Wire.realReply k) v) =
      word (simMemoryCode k) {m with fromSender := v} :=
  simFromSender.put_word k m v

theorem fr_put (v : Option (shape k).Message) :
    wrS simFromReceiver k (word (simMemoryCode k) m) (word (Wire.realReply k) v) =
      word (simMemoryCode k) {m with fromReceiver := v} :=
  simFromReceiver.put_word k m v

theorem stageIs_word (j : Fin 4) (s : Sim.Stage (shape k)) :
    phaseIs j (word (stage k) s) = decide (stageIndex s = j) := by
  rw [phaseIs, SimState.stage_tag, NetworkAux.tagWord_eq4]

theorem isKeysW_word : isKeysW k (word (simMemoryCode k) m) = isKeys m := by
  rw [isKeysW, st_slice, fr_slice, stageIs_word, NetworkAux.mailIs_word]
  rfl

theorem isCorrW_word : isCorrW k (word (simMemoryCode k) m) = isCorr m := by
  rw [isCorrW, st_slice, fr_slice, stageIs_word, NetworkAux.mailIs_word]
  rfl

theorem keysW_word : keysW k (word (simMemoryCode k) m) = word (Wire.first k) (keysOf k m.fromReceiver) := by
  rw [keysW, fr_slice]
  rfl

theorem corrW_word :
    corrW k (word (simMemoryCode k) m) =
      word (flight5 (batch k) (Wire.fields k)) (corrOf k m.fromReceiver) := by
  rw [corrW, fr_slice]
  rfl

theorem checkW_word (h : BitVec (batch k).wb) :
    checkW k (word (bvCode (batch k).wb) h) = word (stage k) (.check h) := by
  rw [SimState.stage_word]
  rfl

theorem doneW_word : doneW k = word (stage k) .done := by
  rw [SimState.stage_word]
  rfl

theorem runsW_word (q : (shape k).Schedule) : runsW (word (Wire.schedule k) q) = runs q := by
  rcases q with i | i | ⟨i, msg⟩ <;>
    simp only [NetworkAux.sched_deliver, NetworkAux.sched_read, NetworkAux.sched_inject, runsW,
      NetworkAux.schedIs_tag, NetworkAux.schedBit_tag] <;>
    fin_cases i <;> rfl

theorem rmemW_word (q : (shape k).Schedule) :
    rmemW k (word (Wire.schedule k) q) (word (simMemoryCode k) m) =
      word (simMemoryCode k) (rmem q m) := by
  rcases q with i | i | ⟨i, msg⟩
  · simp only [NetworkAux.sched_deliver, rmemW, NetworkAux.schedIs_tag]
    rfl
  · simp only [NetworkAux.sched_read, rmemW, NetworkAux.schedIs_tag]
    rfl
  · rw [rmemW, NetworkAux.schedMsg_inject, NetworkAux.mail_some]
    simp only [NetworkAux.sched_inject, NetworkAux.schedIs_tag, decide_true, ite_true]
    exact fr_put m (some msg)

theorem outW_word (q : (shape k).Schedule) :
    outW k (word (Wire.schedule k) q) (word (simMemoryCode k) m) =
      word (Wire.realReply k) (out q m) := by
  rcases q with i | i | ⟨i, msg⟩ <;>
    simp only [NetworkAux.sched_deliver, NetworkAux.sched_read, NetworkAux.sched_inject, outW,
      NetworkAux.schedIs_tag, NetworkAux.schedBit_tag] <;>
    fin_cases i <;> simp [out, fr_slice, fs_slice, NetworkAux.mail_none]

theorem keysPostW_word (R : (shape k).Response) :
    keysPostW k (word (simMemoryCode k) m) (word (Wire.response k) R) =
      word ((Wire.realReply k).prod (simMemoryCode k))
        (some (.response R), {m with stage := .check m.tape.h, fromSender := some (.response R)}) := by
  rw [keysPostW, h_slice, checkW_word, st_put, ← NetworkAux.mail_response, fs_put, word_prod]

theorem donePostW_word (Y : Payload (batch k)) :
    donePostW k (word (simMemoryCode k) m) (word (flight6 (batch k) (Wire.fields k)) Y) =
      word ((Wire.realReply k).prod (simMemoryCode k))
        (some (.payload Y), {m with stage := .done, fromSender := some (.payload Y)}) := by
  rw [donePostW, doneW_word, st_put, ← NetworkAux.mail_payload, fs_put, word_prod]

theorem noneW_word :
    noneW k (word (simMemoryCode k) m) =
      word ((Wire.realReply k).prod (simMemoryCode k)) (none, m) := by
  rw [noneW, word_prod, NetworkAux.mail_none]

end Exact

/-! ## Polynomial time -/

section Lift
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} (hk : ComputableInPolyTime k e encUnary)
  {qw mw : I → List Bool} (hq : ComputableInPolyTime qw e encBits)
  (hmw : ComputableInPolyTime mw e encBits)

include hk hmw

theorem rdS_lift {G : ℕ → Type} (s : State.Slot simMemoryCode G) :
    ComputableInPolyTime (fun x => rdS s (k x) (mw x)) e encBits := s.slice_ppt hk hmw

theorem wrS_lift {G : ℕ → Type} (s : State.Slot simMemoryCode G) {v : I → List Bool}
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x => wrS s (k x) (mw x) (v x)) e encBits := s.put_ppt hk hmw hv

omit hk hmw in
include hq in
theorem runsW_lift : ComputableInPolyTime (fun x => runsW (qw x)) e encBool :=
  ((NetworkAux.schedIs_lift hq 1).bool_and' (bool_not.comp (NetworkAux.schedBit_lift hq))).bool_or'
    ((NetworkAux.schedIs_lift hq 2).bool_and' (NetworkAux.schedBit_lift hq))

include hq in
theorem rmemW_lift : ComputableInPolyTime (fun x => rmemW (k x) (qw x) (mw x)) e encBits := by
  have hmsg : ComputableInPolyTime (fun x => true :: schedMsg (k x) (qw x)) e encBits :=
    (bitsAppend (const [true]) (bitsTakeWithInput (bitsDropWithInput hq (const 3))
      (Wire.width_message.comp hk))).of_enc_eq fun _ => rfl
  exact (NetworkAux.schedIs_lift hq 2).ite (wrS_lift hk hmw simFromReceiver hmsg) hmw

include hq in
theorem outW_lift : ComputableInPolyTime (fun x => outW (k x) (qw x) (mw x)) e encBits :=
  (NetworkAux.schedIs_lift hq 0).ite ((NetworkAux.schedBit_lift hq).ite
    (rdS_lift hk hmw simFromReceiver) (rdS_lift hk hmw simFromSender))
    (NetworkAux.mailNone_lift hk)

theorem isKeysW_lift : ComputableInPolyTime (fun x => isKeysW (k x) (mw x)) e encBool :=
  (NetworkAux.phaseIs_lift 0 (rdS_lift hk hmw simStage)).bool_and'
    (NetworkAux.mailIs_lift 0 (rdS_lift hk hmw simFromReceiver))

theorem isCorrW_lift : ComputableInPolyTime (fun x => isCorrW (k x) (mw x)) e encBool :=
  (NetworkAux.phaseIs_lift 1 (rdS_lift hk hmw simStage)).bool_and'
    (NetworkAux.mailIs_lift 2 (rdS_lift hk hmw simFromReceiver))

theorem keysW_lift : ComputableInPolyTime (fun x => keysW (k x) (mw x)) e encBits :=
  NetworkAux.decAt_lift (fun x => Wire.first (k x)) (fun x => Wire.full_first (k x))
    (Wire.width_first.comp hk) (const 3) (rdS_lift hk hmw simFromReceiver)

theorem corrW_lift : ComputableInPolyTime (fun x => corrW (k x) (mw x)) e encBits :=
  NetworkAux.decAt_lift (fun x => flight5 (batch (k x)) (Wire.fields (k x)))
    (fun x => Wire.full_flight5 (k x)) (Wire.width_flight5.comp hk) (const 3)
    (rdS_lift hk hmw simFromReceiver)

omit hmw in
theorem stagePad_lift (j : Fin 4) :
    ComputableInPolyTime (fun x => stagePayload (k x) - (stageFields (k x) j).width) e encUnary :=
  unary_sub' ((QromOT.BatchOT.Global.CertifiedPartyUniform.maxWidth_ppt
    fun i => (SimState.uniform_stageFields i).width).comp hk)
    ((SimState.uniform_stageFields j).width.comp hk)

theorem keysPostW_lift {Rw : I → List Bool} (hR : ComputableInPolyTime Rw e encBits) :
    ComputableInPolyTime (fun x => keysPostW (k x) (mw x) (Rw x)) e encBits := by
  have hrep := NetworkAux.mailWord_lift hk 1 hR
  have hc := bitsAppend (bitsAppend (const (tagWord (1 : Fin 4))) (rdS_lift hk hmw simH))
    ((bitsReplicate false).comp (stagePad_lift hk 1))
  exact bitsAppend hrep (wrS_lift hk (wrS_lift hk hmw simStage hc) simFromSender hrep)

theorem donePostW_lift {Yw : I → List Bool} (hY : ComputableInPolyTime Yw e encBits) :
    ComputableInPolyTime (fun x => donePostW (k x) (mw x) (Yw x)) e encBits := by
  have hrep := NetworkAux.mailWord_lift hk 3 hY
  have hd := bitsAppend (const (tagWord (3 : Fin 4) ++ []))
    ((bitsReplicate false).comp (stagePad_lift hk 3))
  exact bitsAppend hrep (wrS_lift hk (wrS_lift hk hmw simStage hd) simFromSender hrep)

theorem noneW_lift : ComputableInPolyTime (fun x => noneW (k x) (mw x)) e encBits :=
  bitsAppend (NetworkAux.mailNone_lift hk) hmw

end Lift

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
