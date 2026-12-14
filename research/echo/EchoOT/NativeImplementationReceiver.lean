module

public import EchoOT.PackedReceiverPorts
public import EchoOT.NativeImplementationTranscript
import all EchoOT.ReceiverMachinePorts
import all EchoOT.LocalUC

/-!
# Native receiver-corruption port program

The online split-echo algorithm supplies the packet and queue logic. This
adapter emits the exact physical read or encoded side command at each
local step, with the next step determined by the actual port reply.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine

def payload : SideAction → Word
  | .invalid => []
  | .halt => [true]
  | .party i w => false :: (i == 1) :: w
  | .send w => true :: false :: w
  | .schedule w => true :: true :: false :: w
  | .program w => true :: true :: true :: w

theorem decode_payload (a : SideAction) (extra : ℕ) :
    SideAction.decode (paddedWord (payload a) extra) = a := by
  cases a with
  | party i w => fin_cases i <;> simp [payload, SideAction.decode, SideAction.ofPayload]
  | _ => simp [payload, SideAction.decode, SideAction.ofPayload]

inductive Request (O : Oracle) (n : ℕ) where
  | oracle (address : O.Address n)
  | action (step : SideAction)

@[expose] def Request.Reply {O : Oracle} {n : ℕ} : Request O n → Type
  | .oracle a => O.Value n a
  | .action _ => Mail

def Request.word {O : Oracle} {n : ℕ} (q : Request O n) (padding : ℕ) : Word :=
  match q with
  | .oracle _ => paddedWord [] padding
  | .action a => paddedWord (payload a) padding

@[expose] def Request.execute {O : Oracle} {n : ℕ} {T : Type} (M : Endpoint O n T)
    (s : Cursor O n T) (q : Request O n) : q.Reply × Cursor O n T :=
  match q with
  | .oracle a => (s.table a, sideStep M s .invalid)
  | .action a => let t := sideStep M s a; (t.mail,t)

theorem Request.cursor_after_word {O : Oracle} {n : ℕ} {T : Type} (M : Endpoint O n T)
    (s : Cursor O n T) (q : Request O n) (padding : ℕ) :
    (q.execute M s).2 = sideStep M s (SideAction.decode (q.word padding)) := by
  cases q with
  | oracle a => simp [Request.execute, Request.word, SideAction.decode, SideAction.ofPayload]
  | action a => exact congrArg (sideStep M s) (decode_payload a padding).symm

inductive Driver (O : Oracle) (n : ℕ) (X : Type) where
  | done (x : X)
  | step (q : Request O n) (next : q.Reply → Driver O n X)

@[expose] def Driver.run {O : Oracle} {n : ℕ} {T X : Type} (M : Endpoint O n T) (s : Cursor O n T) :
    Driver O n X → X × Cursor O n T
  | .done x => (x,s)
  | .step q next => let (o,t) := q.execute M s; (next o).run M t

def Driver.bind {O : Oracle} {n : ℕ} {X Y : Type}
    (p : Driver O n X) (next : X → Driver O n Y) : Driver O n Y :=
  match p with
  | .done x => next x
  | .step q after => .step q fun reply => (after reply).bind next

theorem Driver.run_bind {O : Oracle} {n : ℕ} {T X Y : Type} (M : Endpoint O n T)
    (s : Cursor O n T) (p : Driver O n X) (next : X → Driver O n Y) :
    (p.bind next).run M s = let (x,t) := p.run M s; (next x).run M t := by
  induction p generalizing s with
  | done => rfl
  | step q after ih => exact ih (q.execute M s).1 (q.execute M s).2

section Receiver
variable {K A V Pad : ℕ → Type} (D : ProofDomains.Family K A V Pad)
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  (n : ℕ) (I : Instance D.oracle) (pub : I.Public n)

def proofDriver {X Y : Type}
    (p : ProofInterface.Action (A n) (V n) true X)
    (next : X → Driver D.oracle n Y) : Driver D.oracle n Y :=
  match p with
  | .done x => next x
  | .read a after => .step (.oracle (D.proofAddress n a)) fun answer =>
      proofDriver (after (D.proofAnswer n a answer)) next
  | .program _ a v after =>
    .step (.action (.program ((I.program n).encode
      ⟨D.proofAddress n a,(D.proofAnswer n a).symm v⟩))) fun _ =>
        proofDriver after next

theorem proofDriver_run {X Y : Type} (s : Ports.Live D n I pub)
    (p : ProofInterface.Action (A n) (V n) true X) (next : X → Driver D.oracle n Y) :
    (proofDriver D n I p next).run (I.ideal n {1} pub) s =
      let (x,t) := Ports.runProof D n I pub s p
      (next x).run (I.ideal n {1} pub) t := by
  induction p generalizing s with
  | done => rfl
  | read a after ih =>
    simp only [proofDriver, Driver.run, Request.execute, Ports.runProof, Ports.readAt]
    exact ih _ _
  | program _ a v after ih =>
    simp only [proofDriver, Driver.run, Request.execute, Ports.runProof, Ports.writeAt]
    exact ih _

def lower {X : Type} (p : Program (K n) (A n) (V n) (I.primitives n pub).Message X) :
    Driver D.oracle n X :=
  match p with
  | .done x => .done x
  | .mr a after => .step (.oracle (D.mrAddress n a)) fun answer =>
      lower (after (D.mrAnswer n a answer))
  | .proof act after => proofDriver D n I act (fun x => lower (after x))
  | .choose b after => .step (.action (.party 1 ((I.partyInput n pub).encode (.choose b)))) fun _ =>
      lower after
  | .release after => .step (.action (.schedule (I.idealQuery.encode .release))) fun mail =>
      lower (after ((Ports.response I.idealReply mail).getD .waiting))
  | .poll after => .step (.action (.party 1 ((I.partyInput n pub).encode .poll))) fun mail =>
      lower (after (Ports.response (I.partyOutput n pub) mail))

theorem lower_run {X : Type} (s : Ports.Live D n I pub)
    (p : Program (K n) (A n) (V n) (I.primitives n pub).Message X) :
    (lower D n I pub p).run (I.ideal n {1} pub) s = Ports.run D n I pub s p := by
  induction p generalizing s with
  | done => rfl
  | mr a after ih =>
    exact ih _ _
  | proof act after ih =>
    rw [lower, proofDriver_run]
    cases h : Ports.runProof D n I pub s act with
    | mk x t => simp only [Ports.run, h]; exact ih x t
  | choose b after ih => exact ih _
  | release after ih => exact ih _ _
  | poll after ih => exact ih _ _

inductive Resume where
  | wrapped (mail : Mail)
  | environment

@[expose] def requestProgram {SimTape : Type}
    (keys : I.K n = K n)
    (scheme : ProofInterface.Scheme (A n) (V n) (ProofInterface.Statement (I.primitives n pub))
      (ProofInterface.Witness (I.primitives n pub)) (I.primitives n pub).Proof
      (I.primitives n pub).ProofCoins SimTape)
    (tape : Tape (I.primitives n pub) SimTape) (zero : (I.primitives n pub).Message)
    (s : State (I.primitives n pub)) (q : Network.Query (I.primitives n pub)) :
    Program (K n) (A n) (V n) (I.primitives n pub).Message
      (Network.Reply (I.primitives n pub) × State (I.primitives n pub)) :=
  letI := I.group n
  letI := I.eqKey n
  letI := I.eqChallenge n pub
  cast (congrArg (fun Key =>
    Program Key (A n) (V n) (I.primitives n pub).Message
      (Network.Reply (I.primitives n pub) × State (I.primitives n pub))) keys)
    (netStep _ scheme tape zero s q)

/-- Execute a measured command issued by the wrapped malicious receiver.
Private scheduler replies return to the wrapped machine. Environment messages
and halt go through the original side port. Direct corrupt-party calls do
not access the simulator's private ideal-choice or poll interface. -/
def dispatch {SimTape : Type}
    (keys : I.K n = K n)
    (scheme : ProofInterface.Scheme (A n) (V n) (ProofInterface.Statement (I.primitives n pub))
      (ProofInterface.Witness (I.primitives n pub)) (I.primitives n pub).Proof
      (I.primitives n pub).ProofCoins SimTape)
    (tape : Tape (I.primitives n pub) SimTape) (zero : (I.primitives n pub).Message)
    (s : State (I.primitives n pub)) (cmd : SideAction) :
    Driver D.oracle n (State (I.primitives n pub) × Resume) :=
  match cmd with
  | .schedule w =>
    match (I.realQuery n pub).decode w with
    | none => .done (s,.wrapped (.reply []))
    | some q =>
      (lower D n I pub (requestProgram D n I pub keys scheme tape zero s q)).bind fun (reply,next) =>
        .done (next,.wrapped (.reply (true :: (I.realReply n pub).encode reply)))
  | .send w => .step (.action (.send w)) (fun _ => .done (s,.environment))
  | .halt => .step (.action .halt) (fun _ => .done (s,.environment))
  | .party _ _ | .program _ | .invalid => .done (s,.wrapped (.reply []))

theorem dispatch_schedule {SimTape : Type}
    (keys : I.K n = K n)
    (scheme : ProofInterface.Scheme (A n) (V n) (ProofInterface.Statement (I.primitives n pub))
      (ProofInterface.Witness (I.primitives n pub)) (I.primitives n pub).Proof
      (I.primitives n pub).ProofCoins SimTape)
    (tape : Tape (I.primitives n pub) SimTape) (zero : (I.primitives n pub).Message)
    (s : State (I.primitives n pub)) (q : Network.Query (I.primitives n pub))
    (cursor : Ports.Live D n I pub) :
    (dispatch D n I pub keys scheme tape zero s (.schedule ((I.realQuery n pub).encode q))).run
        (I.ideal n {1} pub) cursor =
      let ((answer,next),t) := Ports.run D n I pub cursor
        (requestProgram D n I pub keys scheme tape zero s q)
      ((next,.wrapped (.reply (true :: (I.realReply n pub).encode answer))),t) := by
  simp only [dispatch, Codec.decode_encode, Driver.run_bind, lower_run]
  rfl

end Receiver
end EchoOT.NativeImplementation.Receiver
