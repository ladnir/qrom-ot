module

public import EchoOT.NativeImplementationReceiverDriver

/-!
# Control of the native corrupt-receiver role

The wrapper alternates the malicious actor with the split-echo port program.
Only the latter can use the ideal receiver's choice, release, and poll ports.
The private state retains the exact mailbox presented to the malicious actor.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine Turing.MultiTapeTM Cslib.Quantum

inductive Phase where
  | environment
  | wrapped (mail : Mail)
  | driving (cmd : SideAction) (log : List Word) (awaiting : Bool)
  | stopped

structure Memory (P : Real.Primitives K) where
  left : ℕ
  network : State P
  phase : Phase

inductive Prepared (O : Oracle) (n : ℕ) (P : Real.Primitives K) where
  | wrapped (input : Word)
  | asks (cmd : SideAction) (log : List Word) (q : Request O n)
  | answered (next : State P) (resume : Resume)
  | stop

/-- Reuse the exact driver readout in both the typed role and the ordinary
word interpreter. -/
@[expose] def prepareCurrent {O : Oracle} {n : ℕ} {P : Real.Primitives K}
    (cmd : SideAction) (log : List Word) : Current O n (State P × Resume) → Prepared O n P
  | .ask q => .asks cmd log q
  | .done x => .answered x.1 x.2
  | .invalid => .stop

section Runtime
variable {K QA V Pad : ℕ → Type} (D : ProofDomains.Family K QA V Pad)
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  (I : Instance D.oracle) (A : Controller D.oracle) (n : ℕ) (pub : I.Public n)

def Memory.initial : Memory (I.primitives n pub) :=
  ⟨A.activations.eval n, {}, .environment⟩

/-- Determine which operation runs during the current physical activation.
The external view is already capped by the simulator. Its recap preserves
the original malicious controller's truncation flag. -/
def prepare {SimTape : Type} (keys : I.K n = K n)
    (scheme : ProofInterface.Scheme (QA n) (V n) (ProofInterface.Statement (I.primitives n pub))
      (ProofInterface.Witness (I.primitives n pub)) (I.primitives n pub).Proof
      (I.primitives n pub).ProofCoins SimTape)
    (tape : Tape (I.primitives n pub) SimTape) (zero : (I.primitives n pub).Message)
    (answers : ResponseCodec D.oracle) (publicWord : Word) (incoming : Mail) (externalView : Word)
    (s : Memory (I.primitives n pub)) : Prepared D.oracle n (I.primitives n pub) :=
  match s.phase with
  | .environment =>
    if s.left = 0 then .stop else .wrapped (recap (A.receive.eval n) externalView)
  | .wrapped w =>
    if s.left = 0 then .stop else .wrapped (A.read n (LocalUC.frame publicWord w))
  | .driving cmd log awaiting =>
    let log := if awaiting then log ++ [incoming.word] else log
    prepareCurrent cmd log ((dispatch D n I pub keys scheme tape zero s.network cmd).peek answers log)
  | .stopped => .stop

theorem prepare_external {SimTape : Type} (keys : I.K n = K n)
    (scheme : ProofInterface.Scheme (QA n) (V n) (ProofInterface.Statement (I.primitives n pub))
      (ProofInterface.Witness (I.primitives n pub)) (I.primitives n pub).Proof
      (I.primitives n pub).ProofCoins SimTape)
    (tape : Tape (I.primitives n pub) SimTape) (zero : (I.primitives n pub).Message)
    (answers : ResponseCodec D.oracle) (publicWord : Word) (incoming : Mail)
    (S : Controller D.oracle) (cap : A.receive.eval n ≤ S.receive.eval n)
    (s : Memory (I.primitives n pub)) (environment : s.phase = .environment) (live : s.left ≠ 0) :
    prepare D I A n pub keys scheme tape zero answers publicWord incoming
      (S.read n (LocalUC.frame publicWord incoming)) s =
      .wrapped (A.read n (LocalUC.frame publicWord incoming)) := by
  simp only [prepare, environment, ite_eq_right live, recap_controller A S n _ cap]

/-- Commit a controller activation. Wrapped outputs are interpreted with
the ordinary side syntax. Native read responses are kept privately, while a
native command's mailbox reply is collected on the next activation. -/
@[expose] def finish (s : Memory (I.primitives n pub))
    (todo : Prepared D.oracle n (I.primitives n pub)) (output response : Word) :
    SideAction × Memory (I.primitives n pub) :=
  match todo with
  | .wrapped _ =>
    let s := {s with left := s.left - 1}
    match SideAction.decode output with
    | .send w => (.send w, {s with phase := .environment})
    | .halt => (.halt, {s with phase := .stopped})
    | .schedule w => (.invalid, {s with phase := .driving (.schedule w) [] false})
    | _ => (.invalid, {s with phase := .wrapped (.reply [])})
  | .asks cmd log (.oracle _) => (.invalid, {s with phase := .driving cmd (log ++ [response]) false})
  | .asks cmd log (.action action) => (action, {s with phase := .driving cmd log true})
  | .answered next (.wrapped w) => (.invalid, {s with network := next, phase := .wrapped w})
  | .answered next .environment => (.invalid, {s with network := next, phase := .environment})
  | .stop => (.halt, {s with phase := .stopped})

theorem finish_oracle (s : Memory (I.primitives n pub)) (cmd : SideAction)
    (log : List Word) (a : D.oracle.Address n) (output : Word) (v : D.oracle.Value n a) :
    finish D I n pub s (.asks cmd log (.oracle a)) output (List.ofFn (D.oracle.encode n a v)) =
      (.invalid, {s with phase := .driving cmd (log ++ [(Request.oracle a).encodeReply v]) false}) := rfl

theorem finish_action (s : Memory (I.primitives n pub)) (cmd : SideAction)
    (log : List Word) (action : SideAction) (output response : Word) :
    finish D I n pub s (.asks cmd log (.action action)) output response =
      (action, {s with phase := .driving cmd log true}) := rfl

theorem finish_wrapped_request (s : Memory (I.primitives n pub)) (input output response payload : Word)
    (scheduled : SideAction.decode output = .schedule payload) :
    finish D I n pub s (.wrapped input) output response =
      (.invalid, {s with left := s.left - 1, phase := .driving (.schedule payload) [] false}) := by
  simp only [finish, scheduled]

theorem prepare_driving_prefix {SimTape : Type} (keys : I.K n = K n)
    (scheme : ProofInterface.Scheme (QA n) (V n) (ProofInterface.Statement (I.primitives n pub))
      (ProofInterface.Witness (I.primitives n pub)) (I.primitives n pub).Proof
      (I.primitives n pub).ProofCoins SimTape)
    (tape : Tape (I.primitives n pub) SimTape) (zero : (I.primitives n pub).Message)
    (answers : ResponseCodec D.oracle) (publicWord : Word) (incoming : Mail) (externalView : Word)
    (s : Memory (I.primitives n pub)) (cmd : SideAction)
    (cursor : Ports.Live D n I pub) (j : ℕ) :
    let model := I.ideal n {1} pub
    let driver := dispatch D n I pub keys scheme tape zero s.network cmd
    let log := (driver.log model cursor).take j
    prepare D I A n pub keys scheme tape zero answers publicWord incoming externalView
      {s with phase := .driving cmd log false} =
      match (driver.runPrefix model j cursor).1.current with
      | .ask q => .asks cmd log q
      | .done (next,resume) => .answered next resume
      | .invalid => .stop := by
  dsimp [prepare]
  rw [Driver.peek_runPrefix]
  cases Driver.current ((dispatch D n I pub keys scheme tape zero s.network cmd).runPrefix (I.ideal n {1} pub) j cursor).1 <;> rfl

end Runtime

section Packed

open PackedInstance

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D)
attribute [local instance] Parameters.prime

/-- The corrupt receiver's native command dispatcher uses the actual
packed algorithms and the existing canonical codecs. -/
noncomputable def packedDispatch (i : ℕ) (matrix : p.Matrix i)
    (tape : Tape (primitives p B i matrix) (SC i)) (s : State (primitives p B i matrix))
    (cmd : SideAction) : Driver D.oracle i (State (primitives p B i matrix) × Resume) :=
  dispatch D i (instanceAt p B D ports) matrix rfl (B.proofSystem i matrix) tape (fun _ => false) s cmd

variable {codes : ProofInterface.Codecs p.Matrix Q V (PackedReceiverPorts.Stmt p)
    (PackedReceiverPorts.Witness p) Proof PC SC} {proverError simError : ℕ → NNReal}

theorem packedSchedule
    (eff : ProofInterface.Efficient codes B.proofSystem proverError simError)
    (i : ℕ) (matrix : p.Matrix i) (tape : Tape (primitives p B i matrix) (SC i))
    (s : State (primitives p B i matrix)) (q : Network.Query (primitives p B i matrix))
    (cursor : Ports.Live D i (instanceAt p B D ports) matrix)
    (enough : eff.simulate.actions i + 5 ≤ cursor.sideLeft) :
    let I := instanceAt p B D ports
    let prog := netStep (primitives p B i matrix) (B.proofSystem i matrix) tape (fun _ => false) s q
    let ((answer,next),t) := Ports.run D i I matrix cursor prog
    (packedDispatch p B D ports i matrix tape s (.schedule ((I.realQuery i matrix).encode q))).run
        (I.ideal i {1} matrix) cursor =
      ((next,.wrapped (.reply (true :: (I.realReply i matrix).encode answer))),t) ∧
    (cursor.sideLeft ≤ t.sideLeft + (eff.simulate.actions i + 5)) := by
  dsimp only
  refine ⟨?_, (PackedReceiverPorts.request p B D ports eff i matrix tape s q cursor enough).2.2.2.2⟩
  have same :
      requestProgram D i (instanceAt p B D ports) matrix rfl (B.proofSystem i matrix)
          tape (fun _ => false) s q =
        netStep (primitives p B i matrix) (B.proofSystem i matrix) tape (fun _ => false) s q := by
    unfold requestProgram
    rfl
  unfold packedDispatch
  erw [dispatch_schedule D i (instanceAt p B D ports) matrix rfl (B.proofSystem i matrix)
    tape (fun _ => false) s q cursor, same]
  generalize hResult : Ports.run D i (instanceAt p B D ports) matrix cursor
    (netStep (primitives p B i matrix) (B.proofSystem i matrix) tape (fun _ => false) s q) = result
  obtain ⟨⟨answer,next⟩,t⟩ := result
  erw [hResult]
  rfl

end Packed

end EchoOT.NativeImplementation.Receiver
