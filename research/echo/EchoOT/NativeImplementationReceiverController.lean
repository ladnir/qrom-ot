module

public import EchoOT.NativeImplementationReceiverRole
public import EchoOT.NativeImplementationCoins
public import EchoOT.PackedPorts

/-!
# Compile the packed corrupt-receiver role

The preparation and completion functions are the split-echo role's actual
state machine. Their word adapters account for public and private decoding,
packet arithmetic, and the local sampler. The same native gate compiler
executes both functions and the wrapped adversary.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine PackedInstance Turing.MultiTapeTM Cslib.Quantum

/-- An ordinary word implementation of a specified local function.
Its runtime certificate covers the decoding and encoding at its own
wire boundaries. It has no oracle or scheduler access. -/
structure WordAdapter {X Y : ℕ → Type} (step : ∀ n, X n → Y n) where
  inputWidth : OracleInputSize → ℕ
  outputWidth : OracleInputSize → ℕ
  decode : ∀ s : OracleInputSize, Word → Option (X s.securityParameter)
  encode : ∀ s : OracleInputSize, Y s.securityParameter → Word
  inputTime : ComputableInPolyTime inputWidth encOracleInputSize encUnary
  outputTime : ComputableInPolyTime outputWidth encOracleInputSize encUnary
  computes : ComputableInPolyTime
    (fun arg : OracleInputSize × Word =>
      match decode arg.1 arg.2 with
      | none => []
      | some x => encode arg.1 (step arg.1.securityParameter x))
    (encPair encOracleInputSize encBits) encBits

@[expose] def WordAdapter.routine {X Y : ℕ → Type} {step : ∀ n, X n → Y n}
    (F : WordAdapter step) : WordRoutine where
  inputs := F.inputWidth
  outputs := F.outputWidth
  run := fun arg =>
    match F.decode arg.1 arg.2 with
    | none => []
    | some x => F.encode arg.1 (step arg.1.securityParameter x)
  inputsTime := F.inputTime
  outputsTime := F.outputTime
  runTime := F.computes

theorem WordAdapter.routine_correct {X Y : ℕ → Type} {step : ∀ n, X n → Y n}
    (F : WordAdapter step) (s : OracleInputSize) (w : Word) (x : X s.securityParameter)
    (decoded : F.decode s w = some x) :
    F.routine.run (s,w) = F.encode s (step s.securityParameter x) := by
  simp [WordAdapter.routine, decoded]

section Packed

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D)
attribute [local instance] Parameters.prime
variable (A : Controller D.oracle) (cap : ℕ → ℕ)

structure Before (i : ℕ) where
  matrix : p.Matrix i
  tape : Tape (primitives p B i matrix) (SC i)
  state : Memory (primitives p B i matrix)
  incoming : Mail
  externalView : Word

structure Planned (i : ℕ) where
  before : Before p B i
  operation : Prepared D.oracle i (primitives p B i before.matrix)

structure After (i : ℕ) where
  plan : Planned p B D i
  wrappedOutput : Word
  readResponse : Word

structure Committed (i : ℕ) where
  matrix : p.Matrix i
  tape : Tape (primitives p B i matrix) (SC i)
  state : Memory (primitives p B i matrix)
  command : SideAction

noncomputable def packedPrepare (C : ResponseCodec D.oracle) (i : ℕ)
    (inbox : Before p B i) : Planned p B D i :=
  let I := instanceAt p B D ports
  let matrix := inbox.matrix
  ⟨inbox, prepare D I A i matrix rfl (B.proofSystem i matrix) inbox.tape (fun _ => false)
    C (I.publicWord i {1} matrix) inbox.incoming inbox.externalView inbox.state⟩

@[expose] def Planned.batch (i : ℕ) (plan : Planned p B D i) : Word :=
  match plan.operation with
  | .wrapped w => batchWord A cap i w
  | _ => List.replicate (batchWidth A cap i) false

def Planned.address (i : ℕ) (plan : Planned p B D i) : Word :=
  match plan.operation with
  | .asks _ _ (.oracle a) => List.ofFn a
  | _ => List.replicate (D.oracle.addressWidth i) false

def Planned.readEnabled (i : ℕ) (plan : Planned p B D i) : Bool :=
  match plan.operation with
  | .asks _ _ (.oracle _) => true
  | _ => false

noncomputable def packedFinish (i : ℕ) (step : After p B D i) : Committed p B i :=
  let I := instanceAt p B D ports
  let base := step.plan.before
  let (action, memory) := finish D I i base.matrix base.state step.plan.operation
    step.wrappedOutput step.readResponse
  ⟨base.matrix, base.tape, memory, action⟩

def Committed.output (i : ℕ) (step : Committed p B i) (padding : ℕ) : Word :=
  paddedWord (payload step.command) padding

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
@[simp] theorem Committed.decode (i : ℕ) (step : Committed p B i) (padding : ℕ) :
    SideAction.decode (step.output p B i padding) = step.command :=
  decode_payload step.command padding

/-- A single parameter-uniform native controller for the corrupt-receiver
role. Its ordinary routines compute the specified local algorithm. Its
layout must place the prepared batch, physical read address, command, and
private suffix in the native windows. -/
noncomputable def packedController (C : ResponseCodec D.oracle)
    (pre : WordAdapter (packedPrepare p B D ports A C))
    (post : WordAdapter (packedFinish p B D ports))
    (L : SimulatorLayout A cap pre.routine post.routine pre.routine.compile post.routine.compile)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) : Controller D.oracle :=
  compiledController A cap pre.routine post.routine L capTime bounded receive ticks

section Canonical

variable (proof : ∀ i, PackedCodec.Format (Proof i)) (value : ∀ i, PackedCodec.Format (V i))

/-- Specialize the role's native code to the canonical packed ports, with
the proof provider's ordinary proof and value formats. -/
noncomputable abbrev canonicalController (C : ResponseCodec D.oracle)
    (pre : WordAdapter (packedPrepare p B D (PackedPorts.ports p B D proof value) A C))
    (post : WordAdapter (packedFinish p B D (PackedPorts.ports p B D proof value)))
    (L : SimulatorLayout A cap pre.routine post.routine pre.routine.compile post.routine.compile)
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounded : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) : Controller D.oracle :=
  packedController p B D (PackedPorts.ports p B D proof value) A cap C pre post L
    capTime bounded receive ticks

end Canonical

end Packed
end EchoOT.NativeImplementation.Receiver
