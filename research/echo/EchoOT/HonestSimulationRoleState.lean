module

public import EchoOT.HonestSimulationRole
public import EchoOT.NativeImplementationRole

/-!
# Native empty-corruption role state and clock

The side wrapper runs its hidden packet preparation once. It then presents
the wrapped adversary with its exact virtual mailbox. Status and release
requests consume the wrapper's own clock while the virtual clock is charged
only for real wrapped activations.
-/

public section

namespace EchoOT.HonestSimulation.Role

open LocalUC NativeImplementation NativeImplementation.Receiver Decision
open Turing.MultiTapeTM Cslib

variable {O : Oracle} {n : ℕ} (I : Instance O) (A : Controller O) (pub : I.Public n)

structure Tape where
  addresses : Real.Branches (I.K n)
  sender : Real.SenderTape (I.primitives n pub)
  payloads : Real.Branches (I.primitives n pub).MessageCipher

inductive Control where
  | external
  | initialRead (entry : Word) (log : List Word)
  | invoke (input : Word)
  | reply (mail : Mail)
  | network (w : Word) (log : List Word) (awaiting : Bool)
  | stopped

structure Memory where
  left : ℕ
  wirePhase : Phase
  packets : Option (Packets (I.primitives n pub))
  control : Control

def Memory.initial : Memory I pub :=
  ⟨A.activations.eval n,.first,none,.external⟩

inductive Pending where
  | wrap (input : Word)
  | load (entry : Word) (log : List Word) (address : O.Address n)
  | cache (entry : Word) (packets : Packets (I.primitives n pub))
  | issue (w : Word) (log : List Word) (cmd : SideAction)
  | resume (phase : Phase) (dest : Resume)
  | stop

@[expose] def initDriver (t : Tape I pub) : Driver O n (Packets (I.primitives n pub)) :=
  let _ := I.group n
  readDriver (packetReads (I.routines n pub) t.addresses t.sender t.payloads)

@[expose] def loading (ans : ResponseCodec O) (t : Tape I pub) (entry : Word) (log : List Word) :
    Pending I pub :=
  match (initDriver I pub t).peek ans log with
  | .ask (.oracle a) => .load entry log a
  | .done packets => .cache entry packets
  | _ => .stop

@[expose] def networkPending (ans : ResponseCodec O) (packets : Packets (I.primitives n pub))
    (phase : Phase) (w : Word) (log : List Word) : Pending I pub :=
  match (dispatch I pub packets phase (.schedule w)).peek ans log with
  | .ask (.action cmd) => .issue w log cmd
  | .done (phase,dest) => .resume phase dest
  | _ => .stop

/-- The public setup is already decoded by the role's outer word routine.
Only the current physical input and the private, previously stored state
are visible here. -/
@[expose] def prepare (answers : ResponseCodec O) (t : Tape I pub) (s : Memory I pub)
    (input : Word) (incoming : Mail) : Pending I pub :=
  match s.control with
  | .external =>
      if s.left = 0 then .stop else
        let wrapped := recap (A.receive.eval n) input
        if s.packets.isSome then .wrap wrapped else loading I pub answers t wrapped []
  | .initialRead entry log => loading I pub answers t entry log
  | .invoke w => if s.left = 0 then .stop else .wrap w
  | .reply m => if s.left = 0 then .stop else .wrap (A.read n (frame (I.publicWord n ∅ pub) m))
  | .network w log waiting =>
      match s.packets with
      | none => .stop
      | some packets =>
        networkPending I pub answers packets s.wirePhase w
          (if waiting then log ++ [incoming.word] else log)
  | .stopped => .stop

/-- The handoff is deterministic on each measured command branch. Private
oracle answers and ideal acknowledgments never become wrapped commands. -/
@[expose] def finish (s : Memory I pub) (next : Pending I pub)
    (actorOutput readResponse : Word) : SideAction × Memory I pub :=
  match next with
  | .wrap _ =>
    let s := {s with left := s.left - 1}
    match SideAction.decode actorOutput with
    | .send w => (.send w,{s with control := .external})
    | .halt => (.halt,{s with control := .stopped})
    | .schedule w => (.invalid,{s with control := .network w [] false})
    | _ => (.invalid,{s with control := .reply (.reply [])})
  | .load entry log _ => (.invalid,{s with control := .initialRead entry (log ++ [readResponse])})
  | .cache entry packets => (.invalid,{s with packets := some packets, control := .invoke entry})
  | .issue w log action => (action,{s with control := .network w log true})
  | .resume phase (.wrapped m) => (.invalid,{s with wirePhase := phase,control := .reply m})
  | .resume phase .environment => (.invalid,{s with wirePhase := phase,control := .external})
  | .stop => (.halt,{s with control := .stopped})

theorem prepare_external_ready (S : Controller O) (budget : A.receive.eval n ≤ S.receive.eval n)
    (answers : ResponseCodec O) (t : Tape I pub) (s : Memory I pub) (m : Mail)
    (outer : s.control = .external) (live : s.left ≠ 0) (present : s.packets.isSome = true) :
    prepare I A pub answers t s (S.read n (frame (I.publicWord n ∅ pub) m)) m =
      .wrap (A.read n (frame (I.publicWord n ∅ pub) m)) := by
  simp only [prepare, outer, ite_eq_right live, present, ↓reduceIte, recap_controller _ _ _ _ budget]

theorem prepare_network_prefix (answers : ResponseCodec O) (t : Tape I pub) (memory : Memory I pub)
    (cursor : S I pub) (packets : Packets (I.primitives n pub)) (present : memory.packets = some packets)
    (w : Word) (j : ℕ) (input : Word) (m : Mail) :
    let d := dispatch I pub packets memory.wirePhase (.schedule w)
    let log := (d.log (I.ideal n ∅ pub) cursor).take j
    prepare I A pub answers t {memory with control := .network w log false} input m =
      match (d.runPrefix (I.ideal n ∅ pub) j cursor).1.current with
      | .ask (.action cmd) => .issue w log cmd
      | .done (phase,dest) => .resume phase dest
      | _ => .stop := by
  dsimp only
  simp only [prepare, present, Bool.false_eq_true, ↓reduceIte, networkPending, Driver.peek_runPrefix]

/-- One setup tick per trusted read plus one to install the cache. No
wrapped quantum state is consumed by those pulses. A valid wire query
uses at most two ideal requests and one resume pulse after the actor
activation. -/
theorem exists_honest_clock (proofCap : ℕ → ℕ) (bound : PolynomiallyBounded proofCap) :
    ∃ ticks : Budget, ∀ n, 3 + proofCap n + 4 * A.activations.eval n + 1 ≤ ticks.eval n := by
  obtain ⟨b, enough⟩ := exists_wrapper_budget (fun n => 3+proofCap n) (fun _ => 4) A.activations
    ((PolynomiallyBounded.const 3).add bound) (PolynomiallyBounded.const 4)
  exact ⟨b, fun n => by have := enough n; omega⟩

end EchoOT.HonestSimulation.Role
