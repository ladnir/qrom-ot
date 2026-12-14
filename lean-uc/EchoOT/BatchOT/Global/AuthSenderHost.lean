import EchoOT.BatchOT.Global.AuthSenderWrite
import EchoOT.BatchOT.Global.AuthenticatedForwardHost
import EchoOT.BatchOT.Global.AuthenticatedTables

/-! Native hosting laws for the corrupt-sender controller at the ideal endpoint. -/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes Position)
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout
open AuthenticatedForward (Run Ports Back Reply NetworkL Access LocalL LocalR
  StockReg SetupState boundProtocol)
open ReceiverRuntime (W Reg)
open Receiver.Sim (FQ FRep)
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped)

variable {P : Params} {Sid : Type} [Session Sid]
variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]

abbrev belowProtocol (s : Sid) (k : ℕ) :=
  (((boundProtocol (P := P) s k {0}).routeCorrupt {0}).shareRight).below
    (Reg P Sid) (Function.Embedding.refl (StockReg P Sid))

abbrev belowSetup {V : Type} (k : ℕ) (e : Empty ↪ V) :=
  (nativeSetup P Sid k).below (Reg P Sid ⊕ Empty) (resolve (O := StockReg P Sid) e)

def liftRuntime (s : Sid) (q : QOp (W P Sid) ⊕ (Σ g,
    Sum.elim (NetworkL P) (Inside (Access s {0}) (LocalL P Sid)) g ↪ W P Sid)) :=
  ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P)
    (Out := OTOutput P.Output) (LP := LP P)
    (NetR := RoutedNetR (OTOutput P.Output) Reply)
    (GSpec := Stamped (Position Sid 2) (LocalR P)))
    (Quantum.GlobalPort.stamp (Access s {0}) q)

/-- The native ideal OT and setup hosted on the sender controller's register. -/
def host {V α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (p : Run P s {0} α) (ot : BatchState P) (g : SetupState P Sid) :
    ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) (α × (BatchState P × SetupState P Sid)) :=
  ((belowProtocol s k).comp (belowSetup (P := P) (Sid := Sid) k e)).runFrom
    (ProbOracleComp.simulate (liftRuntime (P := P) s) p) (ot, g)

def install (s : Sid) (w : Writes (Value (P := P))) : Run P s {0} Bool :=
  (fun
    | .inr (.inr ok) => ok
    | _ => false) <$>
    ProbOracleComp.query (spec := Ports P s {0})
      (.inr ⟨.inl (.inr (.inr w)), (Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)

/-- The private command accepts the complete batch in one activation. -/
theorem host_install {V : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (w : Writes (Value (P := P))) (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (install s w) ot g =
      let r := g.program (.component (⟨s, none⟩ : Position Sid 2)) w
      pure (r.1, ot, r.2) := rfl

def emit (s : Sid) :
    (q : RoutedNetQ 2 (BatchInput P) (Back P)) → Run P s {0} (RoutedNetR (OTOutput P.Output) Reply)
  | .inl ⟨i,x⟩ => by
    cases x with
    | send m => exact ProbOracleComp.query (spec := Ports P s {0}) (.inr ⟨.inl (.inl ⟨i,.send m⟩), (Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
    | choose b => exact ProbOracleComp.query (spec := Ports P s {0}) (.inr ⟨.inl (.inl ⟨i,.choose b⟩), (Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
    | query => exact ProbOracleComp.query (spec := Ports P s {0}) (.inr ⟨.inl (.inl ⟨i,.query⟩), (Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
  | .inr (.inl q) => ProbOracleComp.query (spec := Ports P s {0})
      (.inr ⟨.inl (.inr (.inl q)), (Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
  | .inr (.inr w) => ProbOracleComp.query (spec := Ports P s {0})
      (.inr ⟨.inl (.inr (.inr w)), (Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)

/-- The scoped ordinary interface for the corrupt-sender controller. -/
def callIdeal (s : Sid) (q : FQ P) : Run P s {0} (FRep P) := do
  let r ← emit s (q.map id Sum.inl)
  return match r with
    | .inl out => .inl out
    | .inr (.inl out) => .inr out
    | .inr (.inr _) => .inl none

/-- Ordinary operations preserve the setup and execute the ideal OT transition,
including rejection of a call claiming to be an honest receiver input. -/
theorem host_callIdeal {V : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (q : FQ P) (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (callIdeal s q) ot g = pure
      (match q with
      | .inl (i, x) =>
        if i ∈ ({0} : Finset (Fin 2)) then
          let r := inputStep i x ot
          (.inl r.1, r.2, g)
        else (.inl none, ot, g)
      | .inr q =>
        let r := backdoorStep q ot
        (.inr r.1, r.2, g)) := by
  rcases q with ⟨i,x⟩ | q
  · rcases fin_two_cases i with rfl | rfl <;> cases x <;> rfl
  · cases q <;> rfl

theorem host_pure {V α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (x : α) (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (pure x) ot g = pure (x, ot, g) := by
  erw [host, ProbOracleComp.simulate_pure, Machine.runFrom_pure]
  rfl

theorem host_bind {V α β : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (p : Run P s {0} α) (next : α → Run P s {0} β)
    (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (p >>= next) ot g =
      (host s k e p ot g >>= fun (x, ot', g') => host s k e (next x) ot' g') := by
  erw [host, ProbOracleComp.simulate_bind, Machine.runFrom_bind]
  rfl

theorem host_map {V α β : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (f : α → β) (p : Run P s {0} α) (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (f <$> p) ot g =
      (fun (x, ot', g') => (f x, ot', g')) <$> host s k e p ot g := by
  erw [host, ProbOracleComp.simulate_map, Machine.runFrom_map]
  rfl

theorem host_sample {V α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (p : ProbComp α) (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (ProbOracleComp.sample p) ot g =
      (fun x => (x, ot, g)) <$> ProbOracleComp.sample p := by
  erw [host, ProbOracleComp.simulate_sample, Machine.runFrom_sample]
  rfl

/-- The first-flight command returns true, leaves ideal OT untouched, and
implements exactly the historical table update at the target. -/
theorem host_sender_install {V : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) (K : P.Row → ZMod 2 → P.Key)
    (ot : BatchState P) (g : SetupState P Sid) :
    let post := (g.program (.component (⟨s, none⟩ : Position Sid 2)) (write f z K)).2
    host s k e (install s (write f z K)) ot g = pure (true, ot, post) ∧
    unpack post.lookup = Function.update (unpack g.lookup) s
      ((Programmable.Batch.sender f z K).apply (unpack g.lookup s)) := by
  dsimp only
  constructor
  · rw [host_install]
    rfl
  · let old : Programmable.State P Sid := {tables := unpack g.lookup}
    have h := (program_agrees s f z K old g (read_unpack _).symm rfl rfl).2
    change _ = readTables (Programmable.installFresh old s (.sender f z K)).2.tables at h
    calc
      _ = unpack (readTables (Programmable.installFresh old s (.sender f z K)).2.tables) :=
        congrArg unpack h
      _ = _ := by
        rw [unpack_read, Programmable.installFresh_success _ _ _ rfl rfl]
        simp [Programmable.program, Programmable.register, Programmable.Batch.role, old]

open SessionRouting (Word)
open ReceiverBasisRead (nativeWord closedRead)

def read (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    Run P s {0} (Word (h.outputBits P)) :=
  nativeWord (Sid := Sid) h <$>
    ReceiverBasisRead.readWord Function.Embedding.inl (GlobalLayout.encode s h x)
      (fun op => ProbOracleComp.query (spec := Ports P s {0}) (.inl op))
      (ProbOracleComp.query (spec := Ports P s {0})
        (.inr ⟨.inr (⟨.adversary, trivial⟩, .eval), Function.Embedding.inl⟩))

theorem host_read {V : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V) (h : HashPort)
    (x : Word (h.inputBits P)) (ot : BatchState P) (g : SetupState P Sid) :
    host s k e (read s h x) ot g =
      (fun v => (nativeWord (Sid := Sid) h v, ot, g)) <$>
        closedRead (ReceiverPhysicalTrigger.scratch (P := P) (Sid := Sid))
          (GlobalLayout.encode s h x)
          (Programmable.answer (GlobalLayout.layout P Sid) {tables := unpack g.lookup}) := by
  rw [← answer_lookup]
  rfl

variable {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]

/-- A closed basis read returns the current table value and restores the
simulator's private register, including when the ambient state has advice. -/
theorem closed_read (s : Sid) (k : ℕ) (e : Empty ↪ V) (h : HashPort) (x : Word (h.inputBits P))
    (ot : BatchState P) (g : SetupState P Sid) (ρ : DeviceState (Wires.card V) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (V ⊕ StockReg P Sid))
      (host s k e (read s h x) ot g)
      (zeroExtend ρ (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P)) =
    PMF.pure ((Programmable.portAnswer (unpack g.lookup s) h x, ot, g),
      zeroExtend ρ (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P)) := by
  rw [host_read, ProbOracleComp.runWith_map, ReceiverPhysicalTrigger.run_closedRead_stock,
    PMF.pure_map]
  change PMF.pure ((nativeWord (Sid := Sid) h
    (Programmable.answer (GlobalLayout.layout P Sid) {tables := unpack g.lookup}
      (GlobalLayout.encode s h x)), ot, g), _) = _
  rw [ReceiverBasisRead.nativeWord_answer]
  rfl

/-- Interpret a finite read schedule against the live authenticated bank. -/
def interpretCode (s : Sid) : (q : ReceiverPhysicalTrigger.Action P) →
    Run P s {0} (ReceiverPhysicalTrigger.ActionSpec P q)
  | .inl ⟨h, x⟩ => read s h x
  | .inr _ => pure false

def live (s : Sid) (g : SetupState P Sid) : (q : ReceiverPhysicalTrigger.Action P) →
    Unit → PMF (ReceiverPhysicalTrigger.ActionSpec P q × Unit)
  | .inl ⟨h, x⟩, _ => PMF.pure (Programmable.portAnswer (unpack g.lookup s) h x, ())
  | .inr _, _ => PMF.pure (false, ())

theorem evalCode {α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (code : ProbOracleComp (ReceiverPhysicalTrigger.ActionSpec P) α) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (V ⊕ StockReg P Sid))
      (host s k e (ProbOracleComp.simulate (interpretCode s) code) ot g)
      (zeroExtend ρ (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P)) =
    (ProbOracleComp.runWith (live s g) code ()).map
      (fun (x, _) => ((x, ot, g), zeroExtend ρ
        (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P))) := by
  induction code using ProbOracleComp.induction with
  | pure x =>
    rw [ProbOracleComp.simulate_pure, host_pure, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, host_bind, host_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
      PMF.bind_map, PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext x
    exact ih x
  | query_bind q next ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, host_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
    rcases q with ⟨h, x⟩ | req
    · simp only [interpretCode]
      rw [closed_read, PMF.pure_bind, ProbOracleComp.runWith_query]
      simp only [live, PMF.pure_bind]
      exact ih _
    · simp only [interpretCode, host_pure, ProbOracleComp.runWith_pure, PMF.pure_bind,
        ProbOracleComp.runWith_query, live]
      exact ih _

/-- Once extraction yields the message pairs, the runtime first submits them
as a corrupt sender input and then asks the functionality to release. -/
def submit (s : Sid) (pairs : P.Pairs) : Run P s {0} Unit := do
  let _ ← callIdeal s (.inl (0, .send pairs))
  let _ ← callIdeal s (P := P) (.inr .deliver)
  pure ()

theorem host_submit {V : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (pairs : P.Pairs) :
    host s k e (submit s pairs) ot g =
      pure ((), (backdoorStep .deliver (inputStep 0 (.send pairs) ot).2).2, g) := by
  rw [submit, host_bind, host_callIdeal]
  simp only [Finset.mem_singleton, ite_true, pure_bind]
  rw [host_bind, host_callIdeal]
  simp only [pure_bind]
  rw [host_pure]

omit [Nonempty P.Table] [Nonempty P.Seed] in
/-- With a confirmed choice and a fresh ideal sender input, the first poll
after the submission returns the selected extracted messages. -/
theorem poll_submit (ot : BatchState P) (pairs : P.Pairs) (σ : P.Choice)
    (fresh : ot.senderMsgs = none) (ready : ot.receiverChoice = some σ) (active : ot.aborted = false) :
    (inputStep 1 .query (backdoorStep .deliver (inputStep 0 (.send pairs) ot).2).2).1 =
      some (.delivered (select pairs σ)) := by
  simp [inputStep, backdoorStep, BatchState.receiverOutput, fresh, ready, active]

omit [Nonempty P.Table] [Nonempty P.Seed] in
/-- Rejecting the response before delivery changes the next poll to abort.
Without a delivery or abort, polling still gives no output. -/
theorem poll_before_release (ot : BatchState P) (pending : ot.delivered = false)
    (active : ot.aborted = false) :
    (inputStep 1 .query ot).1 = none ∧
    (inputStep 1 .query (backdoorStep .abort ot).2).1 = some .aborted := by
  simp [inputStep, backdoorStep, BatchState.receiverOutput, pending, active]





end EchoOT.BatchOT.Global.AuthSender
