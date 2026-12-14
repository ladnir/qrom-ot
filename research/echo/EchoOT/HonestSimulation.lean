module

public import EchoOT.LocalUC
import all EchoOT.LocalUC
import all EchoOT.Execution
import all EchoOT.Network
import all EchoOT.Real

/-!
# Honest ports and empty corruption

The real receiver can report a tied first flight before the side controller
has run. The ideal receiver never reports an abort with empty corruption.
Both statements concern the honest party port, independently of the wire view.
-/

public section

namespace EchoOT.HonestSimulation

open LocalUC

section Ports

variable {M : Type}

/-- With honest roles, the ideal sender's offer is empty or contains a pair. -/
@[expose] def Honest (s : Ideal.State M) : Prop :=
  s.corruptSender = false ∧ ∀ s₀ : Ideal.Offer M, s.offer = s₀ → (match s₀ with
    | .aborted => False
    | _ => True)

theorem honest_initial : Honest (Ideal.initial M ∅) := by
  constructor
  · rfl
  · rintro _ rfl
    trivial

theorem honest_input (s : Ideal.State M) (hs : Honest s) (i : Fin 2) (x : Ideal.Input M) :
    Honest (Ideal.inputStep i x s).2 ∧ (Ideal.inputStep i x s).1 ≠ some (.aborted) := by
  rcases s with ⟨corrupt, offer, choice, delivery⟩
  have hcorrupt : corrupt = false := hs.1
  subst corrupt
  cases offer with
  | aborted => exact False.elim (hs.2 .aborted rfl)
  | empty =>
    fin_cases i <;> cases x <;> cases choice <;> cases delivery <;>
      simp_all [Honest, Ideal.inputStep]
  | pair l r =>
    fin_cases i <;> cases x <;> cases choice <;> cases delivery <;>
      simp_all [Honest, Ideal.inputStep]

theorem honest_schedule (s : Ideal.State M) (hs : Honest s) (q : Ideal.Schedule) :
    Honest (Ideal.scheduleStep q s).2 := by
  cases q <;> cases h : Ideal.readiness s <;> cases d : s.delivery <;>
    simpa only [Ideal.scheduleStep, h, d, Honest] using hs

/-- On all reachable ideal paths the only nonempty poll is the selected
message. This also applies after release, repeated polls and late inputs. -/
theorem honest_route (s : Ideal.State M) (hs : Honest s)
    (cmd : Execution.Command (Ideal.Input M) Ideal.Schedule) :
    Honest (Execution.ideal M ∅ s cmd).2 ∧
      (match (Execution.ideal M ∅ s cmd).1 with
      | .party out => out ≠ some .aborted
      | .network _ => True) := by
  cases cmd with
  | honestParty i x =>
    simpa [Execution.ideal, Execution.route] using honest_input s hs i x
  | corruptParty i x => simp [Execution.ideal, Execution.route, hs]
  | network q => simpa [Execution.ideal, Execution.route] using honest_schedule s hs q

end Ports

section ChooseThenPoll

variable {O : Oracle} (I : Instance O) (n : ℕ) (pub : I.Public n) (H : O.Table n)
variable (tapes : Real.ReceiverTape ((I.routines n pub).bind H) ×
  Real.SenderTape ((I.routines n pub).bind H))

abbrev InitialReal := Network.initial tapes

@[expose] def realBefore (e a : ℕ) : Cursor O n (Network.State ((I.routines n pub).bind H)) :=
  {endpoint := InitialReal I n pub H tapes, table := H, envLeft := e, sideLeft := a}

@[expose] def idealBefore (e a : ℕ) : Cursor O n (Ideal.State (I.primitives n pub).Message) :=
  {endpoint := Ideal.initial _ ∅, table := H, envLeft := e, sideLeft := a}

/-- The first choose and the following poll occur on consecutive environment
activations. This definition uses the decoded actions of the native runner. -/
@[expose] def chooseThenPoll {T : Type} (E : Endpoint O n T)
    (s : Cursor O n T) (encodeInput : Ideal.Input (I.primitives n pub).Message → Word)
    (b : Bool) : Option Mail :=
  match envStep E s (.party 1 (encodeInput (.choose b))) with
  | .done _ => none
  | .resume afterChoice =>
    match envStep E afterChoice (.party 1 (encodeInput .poll)) with
    | .done _ => none
    | .resume afterPoll => some afterPoll.mail

omit tapes in
theorem chooseThenPoll_ideal (e a : ℕ) (b : Bool) :
    chooseThenPoll I n pub (I.ideal n ∅ pub) (idealBefore I n pub H e a)
      (I.partyInput n pub).encode b = some (.reply []) := by
  simp [chooseThenPoll, envStep, routeWord, call, acknowledge, encodeReply, idealBefore, Instance.ideal,
    Execution.ideal, Execution.route, Ideal.initial, Ideal.inputStep, Codec.decode_encode]

theorem chooseThenPoll_real (e a : ℕ) (b : Bool) :
    letI := I.group n
    letI := I.eqKey n
    let P := (I.routines n pub).bind H
    let t := Real.addresses P tapes.1 b
    chooseThenPoll I n pub (I.real n ∅ pub H) (realBefore I n pub H tapes e a)
      (I.partyInput n pub).encode b =
        some (.reply (if t false = t true then true :: (I.partyOutput n pub).encode .aborted else [])) := by
  dsimp only
  let _ := I.group n
  let _ := I.eqKey n
  let P := (I.routines n pub).bind H
  let t := Real.addresses P tapes.1 b
  by_cases tied : t false = t true <;>
    simp [chooseThenPoll, envStep, routeWord, call, acknowledge, encodeReply, realBefore, InitialReal,
      Instance.real, OracleRoutines.command, OracleRoutines.reply,
      Execution.real, Execution.route, Network.initial, Network.partyStep, Network.receiverActivate,
      Real.receiverStep.eq_def, Codec.decode_encode, t, P, tied]; rfl

end ChooseThenPoll

section Wire

variable {K : Type} {P : Real.Primitives K}

/-- The four public packets used by the replica. The cryptographic hybrid
supplies this tape independently of the two honest inputs. -/
structure Packets (P : Real.Primitives K) where
  addresses : Real.Branches K
  challenge : Real.Branches P.ChallengeCipher
  proof : P.Proof
  echo : P.Challenge
  payloads : Real.Branches P.MessageCipher

/-- The phase identifies the next scheduled delivery. Availability of the
first and last packets also depends on the ideal status. -/
inductive Phase where
  | first
  | second
  | third
  | fourth
  | finished
  deriving DecidableEq

@[expose] def started : Ideal.Readiness → Bool
  | .waiting => false
  | _ => true

@[expose] def ready : Ideal.Readiness → Bool
  | .ready => true
  | _ => false

@[expose] def Phase.sentSecond : Phase → Bool
  | .first => false
  | _ => true

@[expose] def Phase.sentThird : Phase → Bool
  | .first | .second => false
  | _ => true

@[expose] def Phase.payloadPossible : Phase → Bool
  | .fourth | .finished => true
  | _ => false

/-- The wire step returns its reply, the new phase, and the instruction
to release the receiver's ideal output. It never inspects an honest input. -/
@[expose] def wireStep (tape : Packets P) (view : Ideal.Readiness) (phase : Phase) :
    Network.Query P → Network.Reply P × Phase × Bool
  | .readReceiver index =>
    let packet := match index with
      | 0 => if started view then some (.addresses tape.addresses) else none
      | 1 => if phase.sentThird then some (.echo tape.echo) else none
      | _ => none
    (.receiverPacket packet, phase, false)
  | .readSender index =>
    let packet := match index with
      | 0 => if phase.sentSecond then some (.packet (.challenge tape.challenge tape.proof)) else none
      | 1 => if phase.payloadPossible && ready view then some (.packet (.payloads tape.payloads)) else none
      | _ => none
    (.senderPacket packet, phase, false)
  | .deliverToSender =>
    match phase with
    | .first => if started view then (.ok, .second, false) else (.unavailable, phase, false)
    | .third => (.ok, .fourth, false)
    | _ => (.unavailable, phase, false)
  | .deliverToReceiver =>
    match phase with
    | .second => (.ok, .third, false)
    | .fourth => if ready view then (.ok, .finished, true) else (.unavailable, phase, false)
    | _ => (.unavailable, phase, false)
  | .injectSender _ | .injectReceiver _ => (.denied, phase, false)

theorem wireStep_release (tape : Packets P) (view : Ideal.Readiness) (phase : Phase)
    (q : Network.Query P) :
    (wireStep tape view phase q).2.2 = true ↔
      q = .deliverToReceiver ∧ phase = .fourth ∧ view = .ready := by
  cases q <;> cases phase <;> cases view <;> simp [wireStep, ready, started]

/-- Interpret one network command using the actual ideal scheduler. The outer
controller retains the new phase and forwards only the wire reply to its adversary. -/
@[expose] def simulateNetwork (tape : Packets P) (phase : Phase) (q : Network.Query P)
    (s : Ideal.State P.Message) : Network.Reply P × Phase × Ideal.State P.Message :=
  let (view, current) := Ideal.scheduleStep .status s
  let (reply, next, release) := wireStep tape view phase q
  (reply, next, if release then (Ideal.scheduleStep .release current).2 else current)

/-- At a network activation, the side controller may observe an offer that
arrived after the echo. The real FIFO delivery and ideal release use the
same activation after this observation. -/
theorem simulateNetwork_release (tape : Packets P) (s : Ideal.State P.Message)
    (view : Ideal.readiness s = .ready) :
    simulateNetwork tape .fourth .deliverToReceiver s =
      (.ok, .finished, (Ideal.scheduleStep .release s).2) := by
  cases d : s.delivery <;> simp [simulateNetwork, Ideal.scheduleStep, view, d, wireStep, ready]

theorem simulateNetwork_lateOffer (tape : Packets P) (s : Ideal.State P.Message)
    (started : Ideal.readiness s = .receiverStarted) :
    simulateNetwork tape .fourth .deliverToReceiver s = (.unavailable, .fourth, s) := by
  simp [simulateNetwork, Ideal.scheduleStep, started, wireStep, ready]

theorem simulateNetwork_status (tape : Packets P) (phase : Phase) (q : Network.Query P)
    (s : Ideal.State P.Message) :
    simulateNetwork tape phase q s =
      let (reply, next, release) := wireStep tape (Ideal.readiness s) phase q
      (reply, next, if release then (Ideal.scheduleStep .release s).2 else s) := by
  have status : Ideal.scheduleStep .status s = (Ideal.readiness s, s) := by
    cases h : Ideal.readiness s <;> simp [Ideal.scheduleStep, h]
  simp only [simulateNetwork, status]

open Cslib in
/-- One execution of the wire plan uses only the functionality's backdoor.
The internal status and release replies stay with the simulator. -/
@[expose] def backdoorPlan (tape : Packets P) (phase : Phase) (q : Network.Query P)
    (s : Ideal.State P.Message) : ProbComp (Network.Reply P × Phase × Ideal.State P.Message) := do
  let F := Ideal.functionality P.Message
  let (view, current) ← F.onBackdoor .status s
  let (reply, next, release) := wireStep tape view phase q
  let current ← if release then (Prod.snd <$> F.onBackdoor .release current) else pure current
  pure (reply, next, current)

theorem backdoorPlan_eq (tape : Packets P) (phase : Phase) (q : Network.Query P)
    (s : Ideal.State P.Message) :
    backdoorPlan tape phase q s = pure (simulateNetwork tape phase q s) := by
  simp only [backdoorPlan, Ideal.functionality, simulateNetwork, pure_bind]
  split <;> simp

end Wire

end EchoOT.HonestSimulation
