module

public import EchoOT.Delivery
public import EchoOT.Network
public import EchoOT.ProofInterface

/-!
# Online simulation of the network for a corrupt receiver

The simulator answers the scheduler's six typed network commands. Its only access
to the honest sender's payloads is the reply to an ideal receiver poll following
a unique echo. Before answering a network command it checks whether a pending
late offer is now ready. A readiness check and the following release and poll are
private calls while the simulator owns control.
-/

@[expose] public section

namespace EchoOT.ReceiverMachine

variable {K A V SimTape : Type} (P : Real.Primitives K)

/-- The private tape contains two independently drawn echoes in the split experiment. -/
structure Tape (P : Real.Primitives K) (SimTape : Type) where
  echoes : Real.Branches P.Challenge
  challengeCoins : Real.Branches P.ChallengeCoins
  proofCoins : SimTape
  payloadCoins : Real.Branches P.MessageCoins

inductive Phase (K : Type) where
  | addresses
  | echo (keys : Real.Branches K)
  | pending (keys : Real.Branches K) (choice : Bool)
  | closed

structure State (P : Real.Primitives K) where
  phase : Phase K := .addresses
  fromReceiver : Array (Real.FromReceiver P) := #[]
  fromSender : Array (Network.SenderWire P) := #[]
  nextToSender : ℕ := 0
  nextToReceiver : ℕ := 0

/-- One program, independent of the environment, uses these ports. Only the driver
of the program sees the ideal state or the tables. -/
inductive Program (K A V M X : Type) where
  | done (x : X)
  | mr (k : K) (next : K → Program K A V M X)
  | proof {π : Type} (action : ProofInterface.Action A V true π) (next : π → Program K A V M X)
  | choose (b : Bool) (next : Program K A V M X)
  | release (next : Ideal.Readiness → Program K A V M X)
  | poll (next : Option (Ideal.Output M) → Program K A V M X)

namespace Program

variable {M X Y : Type}
def bind (p : Program K A V M X) (f : X → Program K A V M Y) : Program K A V M Y :=
  match p with
  | .done x => f x
  | .mr k next => .mr k (fun h => (next h).bind f)
  | .proof a next => .proof a (fun π => (next π).bind f)
  | .choose b next => .choose b (next.bind f)
  | .release next => .release (fun r => (next r).bind f)
  | .poll next => .poll (fun r => (next r).bind f)

def run [DecidableEq A] (H : ProofInterface.Tables K A V) (i : Ideal.State M) :
    Program K A V M X → X × ProofInterface.Tables K A V × Ideal.State M
  | .done x => (x,H,i)
  | .mr k next => (next (H.1 k)).run H i
  | .proof a next =>
    let (π, G) := H.run a
    (next π).run G i
  | .choose b next => next.run H (Ideal.inputStep 1 (.choose b) i).2
  | .release next =>
    let (r, j) := Ideal.scheduleStep .release i
    (next r).run H j
  | .poll next =>
    let (v, j) := Ideal.inputStep 1 .poll i
    (next v).run H j

theorem run_bind [DecidableEq A] (p : Program K A V M X) (f : X → Program K A V M Y)
    (H : ProofInterface.Tables K A V) (i : Ideal.State M) :
    (p.bind f).run H i = let (x,G,j) := p.run H i; (f x).run G j := by
  induction p generalizing H i with
  | done => rfl
  | mr k next ih => exact ih _ _ _
  | proof a next ih => exact ih _ _ _
  | choose b next ih => exact ih _ _
  | release next ih => exact ih _ _ _
  | poll next ih => exact ih _ _ _

end Program

abbrev NetProg (X : Type) := Program K A V P.Message X
variable (S : ProofInterface.Scheme A V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SimTape)
    (tape : Tape P SimTape) (zero : P.Message)

def abort (s : State P) : State P := {s with phase := .closed, fromSender := s.fromSender.push .abort}

def finish (s : State P) (keys : Real.Branches K) (b : Bool) (m : P.Message) : State P :=
  let pair := SplitEcho.payloads b zero m
  let c := fun j => P.encM (keys j) (if j then pair.2 else pair.1) (tape.payloadCoins j)
  {s with phase := .closed, fromSender := s.fromSender.push (.packet (.payloads c))}

def sync (s : State P) : NetProg (A := A) (V := V) P (State P) :=
  match s.phase with
  | .pending keys b => .release fun status =>
    match status with
    | .ready => .poll fun reply =>
      match reply with
      | some (.received m) => .done (finish P tape zero s keys b m)
      | _ => .done (abort P s)
    | _ => .done s
  | _ => .done s

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]

def deliver (s : State P) (packet : Real.FromReceiver P) : NetProg (A := A) (V := V) P (State P) :=
  match s.phase, packet with
  | .closed, _ => .done s
  | .addresses, .addresses t =>
    if t false = t true then .done (abort P s)
    else .mr (t true) fun h₁ => .mr (t false) fun h₀ =>
      let keys := fun b => t b + (if b then h₀ else h₁)
      let c := fun b => P.encC (keys b) (tape.echoes b) (tape.challengeCoins b)
      .proof (S.simulate (t,keys,c) tape.proofCoins) fun π =>
        .done {s with phase := .echo keys, fromSender := s.fromSender.push (.packet (.challenge c π))}
  | .echo keys, .echo x =>
    match SplitEcho.extract (tape.echoes false) (tape.echoes true) x with
    | none => .done (abort P s)
    | some b => .choose b (sync P tape zero {s with phase := .pending keys b})
  | _, _ => .done (abort P s)

def netStep (s : State P) (q : Network.Query P) :
    NetProg (A := A) (V := V) P (Network.Reply P × State P) :=
  (sync P tape zero s).bind fun s =>
    match q with
    | .readSender i => .done (.senderPacket (s.fromSender[i]?), s)
    | .readReceiver i => .done (.receiverPacket (s.fromReceiver[i]?), s)
    | .deliverToSender =>
      match s.fromReceiver[s.nextToSender]? with
      | none => .done (.unavailable, s)
      | some p => (deliver P S tape zero {s with nextToSender := s.nextToSender + 1} p).bind
        (fun next => .done (.ok,next))
    | .deliverToReceiver =>
      match s.fromSender[s.nextToReceiver]? with
      | none => .done (.unavailable, s)
      | some _ => .done (.ok,{s with nextToReceiver := s.nextToReceiver + 1})
    | .injectSender _ => .done (.denied,s)
    | .injectReceiver p => .done (.ok,{s with fromReceiver := s.fromReceiver.push p})


variable [DecidableEq A]

/-- On the measured address command, the simulation reads the two specific MR19
answers, runs the witness-free simulator, and retains its installed proof table. -/
theorem receive_addresses (s : State P) (start : s.phase = .addresses)
    (t : Real.Branches K) (distinct : t false ≠ t true)
    (H : ProofInterface.Tables K A V) (i : Ideal.State P.Message) :
    let keys := fun b => t b + H.1 (t (!b))
    let c := fun b => P.encC (keys b) (tape.echoes b) (tape.challengeCoins b)
    let result := ProofInterface.simulateOn S H (t, keys, c) tape.proofCoins
    (deliver P S tape zero s (.addresses t)).run H i =
      ({s with phase := .echo keys, fromSender := s.fromSender.push (.packet (.challenge c result.1))},result.2,i) := by
  dsimp only
  have keys (b : Bool) : (if b then H.1 (t false) else H.1 (t true)) = H.1 (t (!b)) := by
    cases b <;> rfl
  simp [deliver, start, distinct, Program.run, keys, ProofInterface.simulateOn]

theorem reject_echo (s : State P) (keys : Real.Branches K) (wait : s.phase = .echo keys)
    (x : P.Challenge) (miss : SplitEcho.extract (tape.echoes false) (tape.echoes true) x = none)
    (H : ProofInterface.Tables K A V) (i : Ideal.State P.Message) :
    (deliver P S tape zero s (.echo x)).run H i = (abort P s,H,i) := by
  simp [deliver, wait, miss, Program.run]

/-- Before the honest sender submits its input the simulator registers its choice and
leaves the network waiting. No fabricated payload or ideal release is observable. -/
theorem echo_before_offer (s : State P) (keys : Real.Branches K) (wait : s.phase = .echo keys)
    (x : P.Challenge) (b : Bool) (unique : SplitEcho.extract (tape.echoes false) (tape.echoes true) x = some b)
    (H : ProofInterface.Tables K A V) :
    let i := Ideal.initial P.Message {1}
    (deliver P S tape zero s (.echo x)).run H i =
      ({s with phase := .pending keys b},H,(Ideal.inputStep 1 (.choose b) i).2) := by
  simp [deliver, wait, unique, sync, Program.run, Ideal.inputStep, Ideal.initial,
    Ideal.scheduleStep, Ideal.readiness]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
/-- Inputs may be supplied after the echo. Synchronizing the queue releases exactly the
ideal selected value and encrypts zeros on the other branch. -/
theorem sync_after_offer (s : State P) (keys : Real.Branches K) (b : Bool)
    (wait : s.phase = .pending keys b) (l r : P.Message) (H : ProofInterface.Tables K A V) :
    let i := Ideal.waitingForRelease {1} l r b
    let released := (Ideal.scheduleStep .release i).2
    (sync P tape zero s).run H i =
      (finish P tape zero s keys b (Ideal.select l r b),H,(Ideal.inputStep 1 .poll released).2) := by
  simp [sync, wait, Program.run, Ideal.waitingForRelease, Ideal.initial, Ideal.inputStep,
    Ideal.scheduleStep, Ideal.readiness]

theorem echo_after_offer (s : State P) (keys : Real.Branches K) (wait : s.phase = .echo keys)
    (x : P.Challenge) (b : Bool) (unique : SplitEcho.extract (tape.echoes false) (tape.echoes true) x = some b)
    (H : ProofInterface.Tables K A V) (l r : P.Message) :
    let offered := (Ideal.inputStep 0 (.offer l r) (Ideal.initial P.Message {1})).2
    let i := (Ideal.inputStep 1 (.choose b) offered).2
    let released := (Ideal.scheduleStep .release i).2
    (deliver P S tape zero s (.echo x)).run H offered =
      (finish P tape zero {s with phase := .pending keys b} keys b (Ideal.select l r b),
       H,(Ideal.inputStep 1 .poll released).2) := by
  simp [deliver, wait, unique, sync, Program.run, Ideal.initial, Ideal.inputStep,
    Ideal.scheduleStep, Ideal.readiness]

end EchoOT.ReceiverMachine
