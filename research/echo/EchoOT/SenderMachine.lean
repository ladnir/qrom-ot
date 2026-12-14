module

public import EchoOT.ProgramKeys
public import EchoOT.ProofInterface
public import EchoOT.Network
public import EchoOT.Execution

/-!
# Online simulator for a corrupt sender

The tape has two labelled addresses and two independent key-generation tapes. The ideal
functionality reports when its receiver has started. At that point the simulator can publish
the addresses without learning the choice. It verifies a delivered confirmation against the
current proof oracle, echoes the decryption on branch zero, and submits both payload
decryptions when the final packet is delivered.
-/
public section
namespace EchoOT.SenderMachine

variable {K A V : Type} (P : Real.Primitives K)

structure Tape (P : Real.Primitives K) where
  addresses : Real.Branches K
  secret : Real.Branches P.Secret
  error : Real.Branches P.Error

inductive Phase where
  | waiting | challenge | payload | closed
  deriving DecidableEq

structure State (P : Real.Primitives K) where
  phase : Phase := .waiting
  fromSender : Array (Network.SenderWire P) := #[]
  fromReceiver : Array (Real.FromReceiver P) := #[]
  nextToSender : ℕ := 0
  nextToReceiver : ℕ := 0
  senderAborted : Bool := false

/-- The simulator sees readiness; neither the private choice nor the selected output
is a result of any of its instructions. -/
inductive Program (K A V M X : Type) where
  | done (x : X)
  | status (next : Ideal.Readiness → Program K A V M X)
  | write (address value : K) (next : Program K A V M X)
  | verify (check : ProofInterface.Action A V false Bool) (next : Bool → Program K A V M X)
  | offer (l r : M) (next : Program K A V M X)
  | abort (next : Program K A V M X)
  | release (next : Program K A V M X)

def Program.bind {M X Y : Type} (x : Program K A V M X) (f : X → Program K A V M Y) :
    Program K A V M Y :=
  match x with
  | .done y => f y
  | .status k => .status fun r => (k r).bind f
  | .write a v k => .write a v (k.bind f)
  | .verify a k => .verify a fun r => (k r).bind f
  | .offer l r k => .offer l r (k.bind f)
  | .abort k => .abort (k.bind f)
  | .release k => .release (k.bind f)

abbrev Command (P : Real.Primitives K) (X : Type) := Program K A V P.Message X

variable [AddCommGroup K] [DecidableEq K]
variable (tape : Tape P)

@[expose] def keys : Real.Branches K := fun b => P.normalKey (tape.secret b) (tape.error b)

def stop (s : State P) : Command (A := A) (V := V) P (State P) :=
  .abort (.release (.done {s with phase := .closed}))

def launch (s : State P) : Command (A := A) (V := V) P (State P) :=
  let t := tape.addresses
  if t false = t true then stop P s else
    .write (t false) (keys P tape true - t true)
      (.write (t true) (keys P tape false - t false)
        (.done {s with phase := .challenge, fromReceiver := s.fromReceiver.push (.addresses t)}))

def sync (s : State P) : Command (A := A) (V := V) P (State P) :=
  match s.phase with
  | .waiting => .status fun r => match r with
    | .waiting => .done s
    | .receiverStarted | .ready => launch P tape s
  | _ => .done s

variable (verify : ProofInterface.Statement P → P.Proof → ProofInterface.Action A V false Bool)

def deliver (s : State P) (packet : Network.SenderWire P) :
    Command (A := A) (V := V) P (State P) :=
  match s.phase, packet with
  | .closed, _ | .waiting, _ => .done s
  | .challenge, .packet (.challenge c π) =>
    .verify (verify (tape.addresses, keys P tape, c) π) fun ok =>
      if ok then .done {s with phase := .payload, fromReceiver := s.fromReceiver.push (.echo (P.decC (tape.secret false) (c false)))}
      else stop P s
  | .payload, .packet (.payloads c) =>
    .offer (P.decM (tape.secret false) (c false)) (P.decM (tape.secret true) (c true))
      (.release (.done {s with phase := .closed}))
  | _, _ => stop P s

/-- Queue the corrupt party's explicit abort. The notice takes effect at receiver delivery. -/
def corruptInput (s : State P) (cmd : Ideal.Input P.Message) : State P :=
  match cmd with
  | .abort => if s.senderAborted then s else
      {s with senderAborted := true, fromSender := s.fromSender.push .abort}
  | _ => s

def netStep (s : State P) (query : Network.Query P) :
    Command (A := A) (V := V) P (Network.Reply P × State P) :=
  (sync P tape s).bind fun s =>
    match query with
    | .readSender i => .done (.senderPacket (s.fromSender[i]?), s)
    | .readReceiver i => .done (.receiverPacket (s.fromReceiver[i]?), s)
    | .injectReceiver _ => .done (.denied,s)
    | .injectSender pkt => if s.senderAborted then .done (.unavailable,s)
        else .done (.ok,{s with fromSender := s.fromSender.push (.packet pkt)})
    | .deliverToSender =>
      match s.fromReceiver[s.nextToSender]? with
      | none => .done (.unavailable,s)
      | some _ => .done (.ok,{s with nextToSender := s.nextToSender + 1})
    | .deliverToReceiver =>
      match s.fromSender[s.nextToReceiver]? with
      | none => .done (.unavailable,s)
      | some pkt => if s.phase = .waiting then .done (.unavailable,s) else
          (deliver P tape verify {s with nextToReceiver := s.nextToReceiver + 1} pkt).bind
            fun next => .done (.ok,next)

variable [DecidableEq A]

/-- The driver holds the shared table and the ideal state. All ideal commands use
the native static-corruption router for a corrupt party zero. -/
def Program.run {M X : Type} (p : Program K A V M X) (H : ProofInterface.Tables K A V)
    (s : Ideal.State M) : X × ProofInterface.Tables K A V × Ideal.State M :=
  match p with
  | .done x => (x,H,s)
  | .status k => let (r,s') := Ideal.scheduleStep .status s; (k r).run H s'
  | .write a v k => k.run (Function.update H.1 a v,H.2) s
  | .verify check k => (k (check.run H.2).1).run H s
  | .offer l r k => k.run H (Ideal.inputStep 0 (.offer l r) s).2
  | .abort k => k.run H (Ideal.inputStep 0 .abort s).2
  | .release k => k.run H (Ideal.scheduleStep .release s).2

theorem run_launch (s : State P) (distinct : tape.addresses false ≠ tape.addresses true)
    (H : ProofInterface.Tables K A V) (i : Ideal.State P.Message) :
    (launch P tape s).run H i =
      ({s with phase := .challenge, fromReceiver := s.fromReceiver.push (.addresses tape.addresses)},
       (Function.update (Function.update H.1 (tape.addresses false) (keys P tape true - tape.addresses true))
          (tape.addresses true) (keys P tape false - tape.addresses false), H.2), i) := by
  simp only [launch, distinct, ↓reduceIte, Program.run]

omit [AddCommGroup K] in
theorem run_echo (s : State P) (phase : s.phase = .challenge)
    (c : Real.Branches P.ChallengeCipher) (π : P.Proof) (H : ProofInterface.Tables K A V)
    (i : Ideal.State P.Message) (accept : ((verify (tape.addresses,keys P tape,c) π).run H.2).1 = true) :
    (deliver P tape verify s (.packet (.challenge c π))).run H i =
      ({s with phase := .payload, fromReceiver := s.fromReceiver.push (.echo (P.decC (tape.secret false) (c false)))}, H, i) := by
  simp only [deliver, phase, Program.run, accept, ↓reduceIte]

omit [AddCommGroup K] in
theorem run_payload (s : State P) (phase : s.phase = .payload)
    (c : Real.Branches P.MessageCipher) (H : ProofInterface.Tables K A V) (i : Ideal.State P.Message) :
    (deliver P tape verify s (.packet (.payloads c))).run H i =
      ({s with phase := .closed}, H, (Ideal.scheduleStep .release
        (Ideal.inputStep 0 (.offer (P.decM (tape.secret false) (c false))
          (P.decM (tape.secret true) (c true))) i).2).2) := by
  simp only [deliver, phase, Program.run]

end EchoOT.SenderMachine
