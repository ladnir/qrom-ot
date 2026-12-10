module

public import EchoOT.NativeSenderIdealSync
public import EchoOT.NativeImplementationReceiverRole
import all EchoOT.NativeSenderIdealPorts
import all EchoOT.LocalUC

/-! The sender wrapper drives private native ports without exposing the receiver's choice. -/

public section

namespace EchoOT.NativeSenderIdealRole

open LocalUC PackedInstance SenderMachine
open NativeSenderChoicePacked
open NativeImplementation (recap)
open NativeImplementation.Receiver
open NativeSenderIdealPorts (Live lower project)
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

inductive Job where
  | synchronize (input : Word)
  | command (action : SideAction)

inductive Resume where
  | ready (input : Word)
  | wrapped (mail : Mail)
  | environment

inductive Phase where
  | environment
  | ready (input : Word)
  | wrapped (mail : Mail)
  | driving (job : Job) (log : List Word) (awaiting : Bool)
  | stopped

structure Memory (P : Real.Primitives K) where
  left : ℕ
  network : SenderMachine.State P
  phase : Phase

inductive Prepared (O : Oracle) (i : ℕ) (P : Real.Primitives K) where
  | wrapped (input : Word)
  | asks (job : Job) (log : List Word) (q : NativeImplementation.Receiver.Request O i)
  | answered (next : SenderMachine.State P) (resume : Resume)
  | stop

def initial (Adv : Controller D.oracle) : Memory (primitives p B i A) :=
  ⟨Adv.activations.eval i, {}, .environment⟩

variable (tape : SenderMachine.Tape (primitives p B i A))

/-- Only the wrapper can issue physical writes and ideal sender commands.
The wrapped machine retains the original real command syntax and replies. -/
noncomputable def dispatch (s : SenderMachine.State (primitives p B i A)) (job : Job) :
    Driver D.oracle i (SenderMachine.State (primitives p B i A) × Resume) :=
  let I := Instance p B D ports
  let P := primitives p B i A
  match job with
  | .synchronize input =>
    (lower D i I A (SenderMachine.sync P tape s)).bind fun next => .done (next,.ready input)
  | .command act =>
    match act with
    | .schedule w =>
      match (I.realQuery i A).decode w with
      | none => .done (s,.wrapped (.reply []))
      | some q =>
        (lower D i I A (SenderMachine.netStep P tape (B.proofSystem i A).verify s q)).bind fun (reply,next) =>
          .done (next,.wrapped (.reply (true :: (I.realReply i A).encode reply)))
    | .party j w =>
      if j = 0 then
        match (I.partyInput i A).decode w with
        | none => .done (s,.wrapped (.reply []))
        | some x => .done (SenderMachine.corruptInput P s x,.wrapped (.reply []))
      else .done (s,.wrapped (.reply []))
    | .send w => .step (.action (.send w)) fun _ => .done (s,.environment)
    | .halt => .step (.action .halt) fun _ => .done (s,.environment)
    | .program _ | .invalid => .done (s,.wrapped (.reply []))

set_option backward.isDefEq.respectTransparency false in
theorem dispatch_schedule (s : SenderMachine.State (primitives p B i A))
    (q : Network.Query (primitives p B i A)) (cursor : Live D i (Instance p B D ports) A) :
    let I := Instance p B D ports
    let prog := SenderMachine.netStep (primitives p B i A) tape (B.proofSystem i A).verify s q
    let ((reply,next),G,j) := prog.run (D.tables i cursor.table) cursor.endpoint
    let (result,out) := (dispatch p B D ports i A tape s (.command (.schedule ((I.realQuery i A).encode q)))).run
      (I.ideal i {0} A) cursor
    result = (next,.wrapped (.reply (true :: (I.realReply i A).encode reply))) ∧
      D.tables i out.table = G ∧ out.endpoint = j := by
  dsimp only
  simp only [dispatch, Codec.decode_encode, Driver.run_bind, Driver.run]
  have hp := NativeSenderIdealPorts.lower_run D i (Instance p B D ports) A cursor
    (SenderMachine.netStep (primitives p B i A) tape (B.proofSystem i A).verify s q)
  unfold NativeSenderIdealPorts.project at hp
  rw [← hp]
  exact ⟨rfl,rfl,rfl⟩

variable (Adv : Controller D.oracle) (answers : ResponseCodec D.oracle)

private def inspect (job : Job) (log : List Word)
    (driver : Driver D.oracle i (SenderMachine.State (primitives p B i A) × Resume)) :
    Prepared D.oracle i (primitives p B i A) :=
  match driver.peek answers log with
  | .ask q => .asks job log q
  | .done (next,resume) => .answered next resume
  | .invalid => .stop

/-- A handoff privately synchronizes before the next wrapped activation.
At zero wrapped budget a fresh handoff stops without programming. An
already issued job still drains its private driver to completion. -/
noncomputable def prepare (publicWord : Word) (incoming : Mail) (externalView : Word)
    (s : Memory (primitives p B i A)) : Prepared D.oracle i (primitives p B i A) :=
  let drive job log := inspect p B D i A answers job log (dispatch p B D ports i A tape s.network job)
  match s.phase with
  | .environment => if s.left = 0 then .stop else
      drive (.synchronize (recap (Adv.receive.eval i) externalView)) []
  | .ready input => if s.left = 0 then .stop else .wrapped input
  | .wrapped w =>
    if s.left = 0 then .stop else .wrapped (Adv.read i (LocalUC.frame publicWord w))
  | .driving job log awaiting => drive job (if awaiting then log ++ [incoming.word] else log)
  | .stopped => .stop

theorem prepare_exhausted_handoff (publicWord : Word) (incoming : Mail) (externalView : Word)
    (s : Memory (primitives p B i A)) (owner : s.phase = .environment) (zero : s.left = 0) :
    prepare p B D ports i A tape Adv answers publicWord incoming externalView s = .stop := by
  simp [prepare,owner,zero]

@[expose] def finish (s : Memory (primitives p B i A))
    (todo : Prepared D.oracle i (primitives p B i A)) (output response : Word) :
    SideAction × Memory (primitives p B i A) :=
  match todo with
  | .wrapped _ =>
    let s := {s with left := s.left - 1}
    match SideAction.decode output with
    | .send w => (.send w, {s with phase := .environment})
    | .halt => (.halt, {s with phase := .stopped})
    | .schedule w => (.invalid, {s with phase := .driving (.command (.schedule w)) [] false})
    | .party j w => (.invalid, {s with phase := .driving (.command (.party j w)) [] false})
    | .program _ | .invalid => (.invalid, {s with phase := .wrapped (.reply [])})
  | .asks job log (.oracle _) => (.invalid, {s with phase := .driving job (log ++ [response]) false})
  | .asks job log (.action action) => (action, {s with phase := .driving job log true})
  | .answered next resume =>
    (.invalid, {s with network := next, phase := match resume with
      | .ready w => .ready w
      | .wrapped w => .wrapped w
      | .environment => .environment})
  | .stop => (.halt, {s with phase := .stopped})

/-- A network command emitted on the last wrapped turn still executes its
entire private driver. Work already caused by a wrapped turn is distinct
from synchronizing at a fresh environment handoff. -/
theorem finish_last_schedule (s : Memory (primitives p B i A))
    (input output response query : Word) (last : s.left = 1)
    (decoded : SideAction.decode output = .schedule query) :
    finish p B D i A s (.wrapped input) output response =
      (.invalid, ⟨0,s.network,.driving (.command (.schedule query)) [] false⟩) := by
  simp [finish,decoded,last]

/-- The private log replays only already returned port answers. -/
theorem prepare_driving_prefix (publicWord : Word) (incoming : Mail) (externalView : Word)
    (s : Memory (primitives p B i A)) (job : Job)
    (cursor : Live D i (Instance p B D ports) A) (j : ℕ) :
    let model := (Instance p B D ports).ideal i {0} A
    let driver := dispatch p B D ports i A tape s.network job
    let log := (driver.log model cursor).take j
    prepare p B D ports i A tape Adv answers publicWord incoming externalView
      {s with phase := .driving job log false} =
      match (driver.runPrefix model j cursor).1.current with
      | .ask q => .asks job log q
      | .done (next,resume) => .answered next resume
      | .invalid => .stop := by
  dsimp [prepare, inspect]
  rw [Driver.peek_runPrefix]
  rfl

end EchoOT.NativeSenderIdealRole
