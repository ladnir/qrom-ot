module

public import EchoOT.HonestSimulationDecisionPeriod
public import EchoOT.NativeImplementationReceiverDriver
import all EchoOT.NativeImplementationReceiverDriver
import all EchoOT.LocalUC
import all EchoOT.Real
import all EchoOT.Execution

/-!
# The empty-corruption simulator program on the actual role port

The role prepares its private transcript by read-only oracle actions.
For each wrapped wire command it uses the actual ideal status and release
backdoor. An authenticated third-party injection remains denied.
-/

public section

namespace EchoOT.HonestSimulation.Role

open LocalUC NativeImplementation.Receiver Decision

variable {O : Oracle} {n : ℕ} {K : Type} [AddCommGroup K] {P : Real.Primitives K}
variable (Q : OracleRoutines O n P)

@[expose] def keysRead (t : Real.Branches K) : Reads O n (Real.Branches K) :=
  .lookup (Q.address (t false)) fun x =>
    .lookup (Q.address (t true)) fun y =>
      .done fun b => if b then t true + Q.decodeKey (t false) x else t false + Q.decodeKey (t true) y

omit [AddCommGroup K] in
@[expose] def retype (H : O.Table n) (r : Packets P) : Packets (Q.bind H) :=
  ⟨r.addresses,r.challenge,r.proof,r.echo,r.payloads⟩

@[expose] def packetReads (t : Real.Branches K) (σ : Real.SenderTape P)
    (payloads : Real.Branches P.MessageCipher) : Reads O n (Packets P) :=
  bindRead (fun keys =>
    let c := fun b => P.encC (keys b) σ.challenge (σ.challengeCoins b)
    bindRead (fun pf => .done ⟨t,c,pf,σ.challenge,payloads⟩)
      (Q.prove t keys c σ.challenge σ.challengeCoins σ.proofCoins)) (keysRead Q t)

theorem keysRead_run (H : O.Table n) (t : Real.Branches K) :
    (keysRead Q t).run H = Real.keys (Q.bind H) t := by
  funext b
  cases b <;> rfl

theorem packetReads_run (H : O.Table n) (t : Real.Branches K) (σ : Real.SenderTape P)
    (payloads : Real.Branches P.MessageCipher) :
    retype Q H ((packetReads Q t σ payloads).run H) =
      simulatorPackets t (Q.senderTape H σ) payloads := by
  unfold packetReads
  rw [bindRead_run, keysRead_run, bindRead_run]
  rfl

theorem packetReads_cap (t : Real.Branches K) (σ : Real.SenderTape P)
    (payloads : Real.Branches P.MessageCipher) (cap : ℕ)
    (reads : ∀ keys c, readWithin (Q.prove t keys c σ.challenge σ.challengeCoins σ.proofCoins) cap) :
    readWithin (packetReads Q t σ payloads) (2+cap) := by
  unfold packetReads
  have pair : readWithin (keysRead Q t) 2 := by
    intro x y
    trivial
  apply readWithin_bind _ _ 2 _ pair
  intro keys
  rw [← Nat.add_zero cap]
  apply readWithin_bind _ _ cap 0 (reads keys _)
  intro p
  trivial


section NativeReads

variable {T X : Type} (M : Endpoint O n T)

@[expose] def readDriver : Reads O n X → Driver O n X
  | .done a => .done a
  | .lookup a followed => .step (.oracle a) fun value => readDriver (followed value)

/-- Every trusted read uses one side-clock pulse and keeps the table and
ideal state. Its mailbox acknowledgment stays inside the role. -/
theorem readDriver_run (p : Reads O n X) (s : Cursor O n T) :
    let (result,t) := (readDriver p).run M s
    result = p.run s.table ∧ t.endpoint = s.endpoint ∧ t.table = s.table ∧
      t.next = s.next ∧ t.envLeft = s.envLeft ∧ t.sideLeft = s.sideLeft - count s.table p := by
  induction p generalizing s with
  | done => simp [readDriver, Driver.run, Reads.run, count]
  | lookup a after ih =>
    let t := sideStep M s .invalid
    have same : t = {s with sideLeft := s.sideLeft - 1, mail := .reply []} := rfl
    have step := ih (s.table a) t
    rw [same] at step
    simp only [readDriver, Driver.run, Request.execute, Reads.run, count]
    have source : sideStep M s .invalid =
        {s with sideLeft := s.sideLeft - 1, mail := .reply []} := rfl
    rw [source]
    rcases result : (readDriver (after (s.table a))).run M
        {s with sideLeft := s.sideLeft - 1, mail := .reply []} with ⟨out,u⟩
    rw [result] at step
    rcases step with ⟨data, endpoint, table, owner, budget, clock⟩
    exact ⟨data, endpoint, table, owner, budget, by simpa only [Nat.sub_sub] using clock⟩


theorem readDriver_log_length (p : Reads O n X) (s : Cursor O n T) :
    ((readDriver p).log M s).length = count s.table p := by
  induction p generalizing s with
  | done => rfl
  | lookup a follow ih =>
    simp only [readDriver, Driver.log, Request.execute, List.length_cons, count]
    rw [ih (s.table a) (sideStep M s .invalid)]
    exact Nat.add_comm _ _


end NativeReads

section Schedule

variable (I : Instance O) (pub : I.Public n)

abbrev S := Cursor O n (Ideal.State (I.primitives n pub).Message)

@[expose] def statusReply (mail : Mail) : Ideal.Readiness :=
  match mail with
  | .reply (true :: w) => (I.idealReply.decode w).getD .waiting
  | _ => .waiting

@[expose] def scheduleWire (packets : Packets (I.primitives n pub)) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) :
    Driver O n (Network.Reply (I.primitives n pub) × Phase) :=
  .step (.action (.schedule (I.idealQuery.encode .status))) fun mail =>
    let (reply, next, release) := wireStep packets (statusReply I mail) phase q
    if release then
      .step (.action (.schedule (I.idealQuery.encode .release))) (fun _ => .done (reply,next))
    else .done (reply,next)

theorem status_native (s : S I pub) :
    sideStep (I.ideal n ∅ pub) s (.schedule (I.idealQuery.encode .status)) =
      {s with sideLeft := s.sideLeft - 1, mail := .reply (true :: I.idealReply.encode (Ideal.readiness s.endpoint))} := by
  simp [sideStep, Instance.ideal, Execution.ideal, Execution.route, call, encodeReply, acknowledge,
    Codec.decode_encode, Ideal.scheduleStep]

theorem release_native (s : S I pub) :
    (sideStep (I.ideal n ∅ pub) s (.schedule (I.idealQuery.encode .release))).endpoint =
      (Ideal.scheduleStep .release s.endpoint).2 := by
  simp [sideStep, Instance.ideal, Execution.ideal, Execution.route, call, acknowledge, Codec.decode_encode]

/-- The macro ideal replica and the native private status/release program
have the same ideal state, outgoing wire packet, and phase. -/
theorem scheduleWire_macro (packets : Packets (I.primitives n pub)) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) (s : S I pub) :
    let ((out,next),endCursor) := (scheduleWire I pub packets phase q).run (I.ideal n ∅ pub) s
    (out,next,endCursor.endpoint) = simulateNetwork packets phase q s.endpoint := by
  simp only [scheduleWire, Driver.run, Request.execute, status_native, statusReply, Codec.decode_encode,
    Option.getD_some]
  rw [simulateNetwork_status]
  rcases result : wireStep packets (Ideal.readiness s.endpoint) phase q with ⟨reply,next,release⟩
  cases release
  · rfl
  · simp only [↓reduceIte, Driver.run, Request.execute, release_native]

def scheduleCharge (packets : Packets (I.primitives n pub)) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) (s : S I pub) : ℕ :=
  if (wireStep packets (Ideal.readiness s.endpoint) phase q).2.2 then 2 else 1

theorem scheduleWire_effect (packets : Packets (I.primitives n pub)) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) (s : S I pub) :
    let t := ((scheduleWire I pub packets phase q).run (I.ideal n ∅ pub) s).2
    t.table = s.table ∧ t.next = s.next ∧ t.envLeft = s.envLeft ∧
      t.sideLeft = s.sideLeft - scheduleCharge I pub packets phase q s := by
  simp only [scheduleWire, Driver.run, Request.execute, status_native, statusReply, Codec.decode_encode,
    Option.getD_some, scheduleCharge]
  rcases wx : wireStep packets (Ideal.readiness s.endpoint) phase q with ⟨reply,next,release⟩
  cases release
  · simp [Driver.run]
  · simp only [↓reduceIte, Driver.run, Request.execute, sideStep, Instance.ideal, Codec.decode_encode,
      call, acknowledge]
    cases Ideal.scheduleStep .release s.endpoint
    simp
    omega



/-- Exactly one status and at most one release belong to a virtual
network activation. The remaining side pulses are local wrapper work. -/
theorem scheduleWire_log_length (packets : Packets (I.primitives n pub)) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) (s : S I pub) :
    ((scheduleWire I pub packets phase q).log (I.ideal n ∅ pub) s).length =
      scheduleCharge I pub packets phase q s := by
  simp only [scheduleWire, Driver.log, Request.execute, status_native, statusReply,
    Codec.decode_encode, Option.getD_some, scheduleCharge, List.length_cons]
  rcases wx : wireStep packets (Ideal.readiness s.endpoint) phase q with ⟨reply,next,k⟩
  cases k <;> rfl


/-- The physical scheduler and the macro replica use exactly the same tagged
network packet. Retyping the packet retains all key, proof and ciphertext fields. -/
theorem macro_route_network (H : O.Table n) (packets : Packets (I.primitives n pub))
    (s : Ideal.State (I.primitives n pub).Message) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) :
    let R := replicaEndpoint I n pub H (retype (I.routines n pub) H packets)
    let (reply,next,ideal) := simulateNetwork packets phase q s
    R.route (s,phase) (.network q) = (.network reply,ideal,next) := by
  let Q := I.routines n pub
  dsimp only
  unfold replicaEndpoint withRoute replicaAt replicaRoute
  simp only [OracleRoutines.command, simulateNetwork_status]
  let f := wireStep packets (Ideal.readiness s) phase q
  let g := wireStep (retype Q H packets) (Ideal.readiness s) phase (Q.realQuery H q)
  have answer : Q.realReply H g.1 = f.1 :=
    wire_retype Q H packets (Ideal.readiness s) phase q
  have control : g.2 = f.2 := by
    unfold f g
    cases q with
    | readSender i | readReceiver i => cases i <;> rfl
    | deliverToSender | deliverToReceiver => cases phase <;> cases Ideal.readiness s <;> rfl
    | injectSender p | injectReceiver p => cases p <;> rfl
  change (Execution.Reply.network (Q.realReply H g.1),
      (if g.2.2 then (Ideal.scheduleStep .release s).2 else s),g.2.1) =
    (Execution.Reply.network f.1,(if f.2.2 then (Ideal.scheduleStep .release s).2 else s),f.2.1)
  rw [answer, control]

/-- The wrapped actor gives only decoded real-network commands to this
driver. Non-network commands are reproduced in its private mailbox or
forwarded to the actual environment. -/
@[expose] def dispatch (packets : Packets (I.primitives n pub)) (phase : Phase)
    (cmd : SideAction) : Driver O n (Phase × Resume) :=
  match cmd with
  | .schedule w =>
      match (I.realQuery n pub).decode w with
      | none => .done (phase,.wrapped (.reply []))
      | some q => (scheduleWire I pub packets phase q).bind fun (reply,next) =>
          .done (next,.wrapped (.reply (true :: (I.realReply n pub).encode reply)))
  | .send w => .step (.action (.send w)) (fun _ => .done (phase,.environment))
  | .halt => .step (.action .halt) (fun _ => .done (phase,.environment))
  | .party _ _ | .program _ | .invalid => .done (phase,.wrapped (.reply []))

theorem dispatch_schedule (packets : Packets (I.primitives n pub)) (phase : Phase)
    (q : Network.Query (I.primitives n pub)) (s : S I pub) :
    let ((next,resume),t) := (dispatch I pub packets phase
      (.schedule ((I.realQuery n pub).encode q))).run (I.ideal n ∅ pub) s
    let (reply,phase',ideal) := simulateNetwork packets phase q s.endpoint
    (next,resume,t.endpoint) = (phase',.wrapped (.reply (true :: (I.realReply n pub).encode reply)),ideal) := by
  have same := scheduleWire_macro I pub packets phase q s
  generalize observed : (scheduleWire I pub packets phase q).run (I.ideal n ∅ pub) s = answer
  obtain ⟨⟨out,next⟩,cursor⟩ := answer
  rw [observed] at same
  simp only [dispatch, Codec.decode_encode, Driver.run_bind, observed, Driver.run]
  rw [← same]


end Schedule
end EchoOT.HonestSimulation.Role
