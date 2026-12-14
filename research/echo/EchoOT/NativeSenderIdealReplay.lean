module

public import EchoOT.NativeSenderIdealRole
public import EchoOT.NativeSenderReceiptStep
import all EchoOT.SenderMachine
import all EchoOT.NativeSenderReceipt
import all EchoOT.NativeSenderReceiptStep
import all EchoOT.Ideal
import all EchoOT.Execution

/-! Compare the sender's typed ideal-port program to the extracted FIFO machine. -/

public section

namespace EchoOT.NativeSenderIdealReplay

open NativeSenderReceipt (St Item wire due echoStep closeStep abortStep classifyPayload)
open ProofInterface (Tables Scheme Statement Witness)

variable {K Q V SC : Type} (P : Real.Primitives K) (tape : SenderMachine.Tape P)

def chosen (b : Bool) : Ideal.State P.Message :=
  (Ideal.inputStep 1 (.choose b) (Ideal.initial P.Message {0})).2

def shadowState (s : St P) : SenderMachine.State P where
  phase := match s.phase with
    | .confirmation _ => .challenge
    | .payload => .payload
    | .closed => .closed
  fromSender := s.fromSender.map SenderBeforeChoice.unpack
  fromReceiver := s.fromReceiver.map ReceiverBeforeFlight.unpack
  nextToSender := s.nextToSender
  nextToReceiver := s.nextToReceiver
  senderAborted := s.senderAborted

abbrev RoleState := SenderMachine.State P × Ideal.State P.Message

structure Related (b : Bool) (s : St P) (x : RoleState P) : Prop where
  network : x.1 = shadowState P s
  addresses : ∀ t, s.phase = .confirmation t → t = tape.addresses
  choice : x.2.choice = some b
  open_state : s.phase ≠ .closed → x.2 = chosen P b
  output : (Ideal.inputStep 1 .poll x.2).1 = s.output

private theorem poll_consumed {M : Type} (x : Ideal.State M) :
    (Ideal.inputStep 1 .poll (Ideal.inputStep 1 .poll x).2).1 = none := by
  obtain ⟨c,o,b,d⟩ := x
  cases o <;> cases b <;> cases d <;> rfl

private theorem poll_choice {M : Type} (x : Ideal.State M) :
    (Ideal.inputStep 1 .poll x).2.choice = x.choice := by
  obtain ⟨c,o,b,d⟩ := x
  cases o <;> cases b <;> cases d <;> rfl

private theorem poll_open (b : Bool) :
    Ideal.inputStep 1 .poll (chosen P b) = (none,chosen P b) := rfl

theorem first_related (s : SenderBeforeChoice.St P) (b : Bool) :
    Related P tape b (NativeSenderReceipt.first s tape.addresses)
      (shadowState P (NativeSenderReceipt.first s tape.addresses),chosen P b) :=
  ⟨rfl,fun _ e => NativeSenderReceipt.Phase.confirmation.inj e.symm,rfl,fun _ => rfl,rfl⟩

/-- Honest commands use the actual ideal receiver port. A repeated choice is
ignored, and a poll consumes exactly the output recorded by the shadow. -/
theorem party_receiver (s : St P) (x : RoleState P) (b : Bool) (h : Related P tape b s x)
    (q : Ideal.Input P.Message) :
    (Ideal.inputStep 1 q x.2).1 = (NativeSenderReceipt.party 1 q s).1 ∧
      Related P tape b (NativeSenderReceipt.party 1 q s).2 (x.1,(Ideal.inputStep 1 q x.2).2) := by
  cases q with
  | offer => exact ⟨rfl,h⟩
  | abort => exact ⟨rfl,h⟩
  | choose j =>
    have same : Ideal.inputStep 1 (.choose j) x.2 = (none,x.2) := by
      simp only [Ideal.inputStep, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte, h.choice]
    rw [same]
    exact ⟨rfl,h⟩
  | poll =>
    refine ⟨h.output,h.network,h.addresses,(poll_choice x.2).trans h.choice,?_,poll_consumed x.2⟩
    intro active
    rw [h.open_state active,poll_open]

/-- Corrupt abort queues a notice. It reaches the ideal functionality only
when a later delivered item closes the receive phase. -/
theorem party_sender (s : St P) (x : RoleState P) (b : Bool) (h : Related P tape b s x)
    (q : Ideal.Input P.Message) :
    Related P tape b (NativeSenderReceipt.party 0 q s).2 (SenderMachine.corruptInput P x.1 q,x.2) := by
  cases q with
  | offer => exact h
  | choose => exact h
  | poll => exact h
  | abort =>
    have ab : x.1.senderAborted = s.senderAborted := congrArg SenderMachine.State.senderAborted h.network
    cases sent : s.senderAborted
    · rw [NativeSenderReceipt.party, SenderMachine.corruptInput, ab, sent]
      simp only [↓reduceIte, Bool.false_eq_true]
      refine ⟨?_,h.addresses,h.choice,h.open_state,h.output⟩
      simp only [h.network, shadowState, Array.map_push, SenderBeforeChoice.unpack]
    · simpa only [NativeSenderReceipt.party, SenderMachine.corruptInput, ab, sent, ↓reduceIte] using h

private theorem run_bind [DecidableEq K] [DecidableEq Q] {M X Y : Type}
    (p : SenderMachine.Program K Q V M X) (f : X → SenderMachine.Program K Q V M Y)
    (H : Tables K Q V) (j : Ideal.State M) :
    (p.bind f).run H j = let (x,G,k) := p.run H j; (f x).run G k := by
  induction p generalizing H j with
  | done => rfl
  | status next ih => exact ih _ _ _
  | write a v next ih => exact ih _ _
  | verify c next ih => exact ih _ _ _
  | offer l r next ih => exact ih _ _
  | abort next ih => exact ih _ _
  | release next ih => exact ih _ _

variable [AddCommGroup K] [DecidableEq K] [DecidableEq Q]
variable (scheme : Scheme Q V (Statement P) (Witness P) P.Proof P.ProofCoins SC)

/-- The extracted receipt uses branch zero for flight three and the ideal
functionality's choice for flight four. Only queued deliveries change phase. -/
def receipt (H : Tables K Q V) (b : Bool) (s : St P) (item : Item P) : St P :=
  match s.phase with
  | .confirmation _ =>
    match NativeSenderReceipt.classifyConfirmation item with
    | .delivered c π =>
      if ((scheme.verify (tape.addresses, SenderMachine.keys P tape, c) π).run H.2).1 then
        echoStep s (P.decC (tape.secret false) (c false))
      else abortStep s
    | .withheld | .abort => abortStep s
  | .payload => closeStep s (SenderSoundness.lastOutput P tape.secret b .extracted (classifyPayload item))
  | .closed => (wire s .deliverToReceiver).2

def extractedWire (H : Tables K Q V) (b : Bool) (s : St P) (q : Network.Query P) :
    Network.Reply P × St P :=
  match q with
  | .deliverToReceiver =>
    match due s with
    | some item => (.ok,receipt P tape scheme H b s item)
    | none => wire s q
  | _ => wire s q

omit [DecidableEq Q] in
private theorem sync_shadow (s : St P) :
    SenderMachine.sync (A := Q) (V := V) P tape (shadowState P s) = .done (shadowState P s) := by
  cases h : s.phase <;> simp [SenderMachine.sync,shadowState,h]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq Q] in
private theorem aborted (b : Bool) (s : St P) :
    Related P tape b (abortStep s)
      (shadowState P (abortStep s),
        (Ideal.scheduleStep .release (Ideal.inputStep 0 .abort (chosen P b)).2).2) := by
  refine ⟨rfl,?_,rfl,?_,rfl⟩
  · intro t phase
    cases phase
  · intro active
    exact (active rfl).elim

omit [AddCommGroup K] [DecidableEq K] [DecidableEq Q] in
private theorem opened (b : Bool) (s : St P) (x : P.Challenge) (out : s.output = none) :
    Related P tape b (echoStep s x) (shadowState P (echoStep s x),chosen P b) := by
  refine ⟨rfl,?_,rfl,fun _ => rfl,?_⟩
  · intro t phase
    cases phase
  · exact (congrArg Prod.fst (poll_open P b)).trans out.symm

omit [AddCommGroup K] in
set_option backward.isDefEq.respectTransparency false in
private theorem delivered (H : Tables K Q V) (b : Bool) (s : St P)
    (entry : Item P) (dueNow : due s = some entry)
    (out : s.output = none) :
    let prog := SenderMachine.deliver P tape scheme.verify
      {shadowState P s with nextToReceiver := s.nextToReceiver + 1} (SenderBeforeChoice.unpack entry)
    let (next,G,j) := prog.run H (chosen P b)
    G = H ∧ Related P tape b (receipt P tape scheme H b s entry) (next,j) := by
  dsimp only
  cases phase : s.phase with
  | closed => simp [due,phase] at dueNow
  | confirmation t =>
    rcases entry with _ | (⟨c,π⟩ | c)
    · have abort := aborted P tape b s
      simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,SenderMachine.stop,
        SenderMachine.Program.run, receipt,NativeSenderReceipt.classifyConfirmation]
      exact ⟨trivial, abort⟩
    · cases accepted : ((scheme.verify (tape.addresses, SenderMachine.keys P tape, c) π).run H.2).1
      · have abort := aborted P tape b s
        simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,SenderMachine.stop,
          SenderMachine.Program.run, receipt,NativeSenderReceipt.classifyConfirmation,accepted, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨trivial, abort⟩
      · have related := opened P tape b s (P.decC (tape.secret false) (c false)) out
        simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,
          SenderMachine.Program.run, receipt,NativeSenderReceipt.classifyConfirmation,accepted, ite_true]
        refine ⟨trivial,⟨?_,related.addresses,related.choice,related.open_state,related.output⟩⟩
        simp only [shadowState,echoStep,Array.map_push,ReceiverBeforeFlight.unpack]
    · have abort := aborted P tape b s
      simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,SenderMachine.stop,
        SenderMachine.Program.run, receipt,NativeSenderReceipt.classifyConfirmation]
      exact ⟨trivial, abort⟩
  | payload =>
    rcases entry with _ | (⟨c,π⟩ | c)
    · have abort := aborted P tape b s
      simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,SenderMachine.stop,
        SenderMachine.Program.run, receipt,classifyPayload]
      exact ⟨trivial, abort⟩
    · have abort := aborted P tape b s
      simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,SenderMachine.stop,
        SenderMachine.Program.run, receipt,classifyPayload]
      exact ⟨trivial, abort⟩
    · simp only [SenderMachine.deliver,shadowState,phase,SenderBeforeChoice.unpack,
        SenderMachine.Program.run, receipt,classifyPayload]
      refine ⟨trivial,⟨rfl,?_,rfl,?_,rfl⟩⟩
      · intro t phase
        cases phase
      · intro active
        exact (active rfl).elim

set_option backward.isDefEq.respectTransparency false in
private theorem quiet (H : Tables K Q V) (s : St P) (j : Ideal.State P.Message) (q : Network.Query P)
    (absent : NativeSenderReceipt.cut s (.network q) = none) :
    (SenderMachine.netStep P tape scheme.verify (shadowState P s) q).run H j =
      (((wire s q).1,shadowState P (wire s q).2),H,j) := by
  simp only [SenderMachine.netStep,run_bind,sync_shadow,SenderMachine.Program.run]
  cases q with
  | readSender | readReceiver => simp [wire,shadowState,SenderMachine.Program.run]
  | injectReceiver => rfl
  | injectSender pkt =>
    cases ab : s.senderAborted <;>
      simp [wire,shadowState,ab,SenderMachine.Program.run,SenderBeforeChoice.unpack_pack]
  | deliverToSender =>
    by_cases aq : s.nextToSender < s.fromReceiver.size
    · simp [wire,shadowState,aq,SenderMachine.Program.run]
    · simp [wire,shadowState,aq,SenderMachine.Program.run]
  | deliverToReceiver =>
    by_cases aq : s.nextToReceiver < s.fromSender.size
    · have closed : s.phase = .closed := by
        cases phase : s.phase <;>
          simp [NativeSenderReceipt.cut,due,phase,Array.getElem?_eq_getElem aq] at absent ⊢
      simp [wire,shadowState,aq,closed,
        SenderMachine.Program.run,SenderMachine.deliver,run_bind]
    · simp [wire,shadowState,aq,SenderMachine.Program.run]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq Q] in
private theorem quiet_fields (s : St P) (q : Network.Query P) :
    (wire s q).2.phase = s.phase ∧ (wire s q).2.output = s.output := by
  cases q <;> simp only [wire, and_self] <;> split <;> exact ⟨rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every decoded native network command has the extracted response. Missing
deliveries leave the functionality pending. Queued aborts and wrong-flight
packets close it, while an accepted confirmation queues the extracted echo. -/
theorem net (H : Tables K Q V) (b : Bool) (s : St P) (x : RoleState P) (h : Related P tape b s x)
    (q : Network.Query P) :
    let ((reply,next),G,j) := (SenderMachine.netStep P tape scheme.verify x.1 q).run H x.2
    let (answer,t) := extractedWire P tape scheme H b s q
    reply = answer ∧ G = H ∧ Related P tape b t (next,j) := by
  dsimp only
  rw [h.network]
  cases decision : NativeSenderReceipt.cut s (.network q) with
  | none =>
    have routeEq : extractedWire P tape scheme H b s q = wire s q := by
      cases q <;> simp_all only [extractedWire,NativeSenderReceipt.cut]
    rw [quiet P tape scheme H s x.2 q decision,routeEq]
    have unchanged := quiet_fields P s q
    exact ⟨rfl,rfl,rfl,fun t e => h.addresses t (unchanged.1.symm.trans e),h.choice,
      fun e => h.open_state (unchanged.1 ▸ e),h.output.trans unchanged.2.symm⟩
  | some item =>
    have deliver : q = .deliverToReceiver := by cases q <;> simp [NativeSenderReceipt.cut] at decision ⊢
    subst q
    change due s = some item at decision
    have notClosed : s.phase ≠ .closed := by
      intro closed
      simp [due,closed] at decision
    have itemQueued : s.fromSender[s.nextToReceiver]? = some item := by
      cases phase : s.phase <;> simp_all [due]
    have actualQueued : (shadowState P s).fromSender[(shadowState P s).nextToReceiver]? =
         some (SenderBeforeChoice.unpack item) := by
      simp [shadowState, Array.getElem?_map,itemQueued]
    have state := h.open_state notClosed
    have out : s.output = none := h.output.symm.trans (by rw [state,poll_open])
    have waiting : (shadowState P s).phase ≠ .waiting := by cases phase : s.phase <;> simp [shadowState,phase]
    rw [state]
    simp only [SenderMachine.netStep, run_bind, sync_shadow, SenderMachine.Program.run, actualQueued,
      ite_eq_right waiting, extractedWire, decision]
    exact ⟨trivial, delivered P tape scheme H b s item decision out⟩

end EchoOT.NativeSenderIdealReplay
