module

public import EchoOT.NativeSenderReceipt
public import EchoOT.NativeSenderChoiceLaw
import all EchoOT.NativeSenderReceipt
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.NativeCutMap
import all EchoOT.SenderBeforeChoice
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.LocalUC
import all EchoOT.Execution
import all EchoOT.Network
import all EchoOT.Real
import all EchoOT.SenderProgramming

/-! The stopped native execution before the next queued receiver delivery. -/

public section

namespace EchoOT.NativeSenderReceipt

open LocalUC NativeReplay NativeReplayScheduler NativeCutMap HonestSimulation

variable {O : Oracle} {i : ℕ} {K : Type} {P : Real.Primitives K}
variable (Q : OracleRoutines O i P) (G : O.Table i)

private theorem command_wire (s : St P) (q : Network.Query P) :
    Prod.map (Q.realReply G) id (wire (P := Q.bind G) s (Q.realQuery G q)) = wire s q := by
  cases q with
  | readSender j =>
    have convert (o : Option (Item P)) :
        Q.realReply G (.senderPacket (o.map (SenderBeforeChoice.unpack (P := Q.bind G)))) =
          .senderPacket (o.map (SenderBeforeChoice.unpack (P := P))) := by
      rcases o with _ | (_ | (v | v)) <;> rfl
    exact congrArg (fun reply => (reply,s)) (convert s.fromSender[j]?)
  | readReceiver j =>
    have convert (o : Option (Real.Branches K ⊕ P.Challenge)) :
        Q.realReply G (.receiverPacket (o.map (ReceiverBeforeFlight.unpack (P := Q.bind G)))) =
          .receiverPacket (o.map (ReceiverBeforeFlight.unpack (P := P))) := by
      rcases o with _ | (v | v) <;> rfl
    exact congrArg (fun reply => (reply,s)) (convert s.fromReceiver[j]?)
  | injectSender p =>
    cases h : s.senderAborted <;> cases p <;> simp [wire,h,OracleRoutines.realQuery] <;> rfl
  | injectReceiver p => cases p <;> rfl
  | deliverToSender =>
    by_cases h : s.nextToSender < s.fromReceiver.size <;>
      simp [wire,h,OracleRoutines.realQuery] <;> (first | erw [ite_eq_left h] | erw [ite_eq_right h]) <;> rfl
  | deliverToReceiver =>
    by_cases h : s.nextToReceiver < s.fromSender.size <;>
      simp [wire,h,OracleRoutines.realQuery] <;> (first | erw [ite_eq_left h] | erw [ite_eq_right h]) <;> rfl

private theorem command_route (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    Prod.map (Q.reply G) id (route (P := Q.bind G) s (Q.command G q)) = route s q := by
  cases q with
  | honestParty j x | corruptParty j x =>
    by_cases hi : j ∈ ({0} : Finset (Fin 2)) <;>
      simp [route, Execution.route, OracleRoutines.command, hi, Prod.map, OracleRoutines.reply] <;> rfl
  | network q =>
    have h := command_wire Q G s q
    change Prod.map (Q.reply G) id (Prod.map Execution.Reply.network id (wire (P := Q.bind G) s (Q.realQuery G q))) =
      Prod.map Execution.Reply.network id (wire s q)
    rw [← h]
    cases wire (P := Q.bind G) s (Q.realQuery G q)
    rfl

private theorem command_cut (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    cut (P := Q.bind G) s (Q.command G q) = cut s q := by
  cases q with
  | honestParty | corruptParty => rfl
  | network q => cases q with
    | injectSender p | injectReceiver p => cases p <;> rfl
    | _ => rfl

variable (I : Instance O) (i : ℕ) (pub : I.Public i)
abbrev Base := I.primitives i pub
abbrev Short := St (Base I i pub)

def firstSnapshot (before : Snapshot (SenderBeforeChoice.Short I i pub))
    (t : Real.Branches (I.K i)) : Snapshot (Short I i pub) :=
  ⟨first before.endpoint t,before.next,.reply [],before.envLeft - 1,before.sideLeft⟩

def collisionSnapshot (before : Snapshot (SenderBeforeChoice.Short I i pub)) : Snapshot (Short I i pub) :=
  ⟨⟨.closed,before.endpoint.outgoing,#[],0,0,before.endpoint.aborted,some .aborted⟩,
    before.next,.reply [],before.envLeft - 1,before.sideLeft⟩

@[expose] def endpoint : Endpoint O i (Short I i pub) where
  In := Ideal.Input (Base I i pub).Message
  Out := Ideal.Output (Base I i pub).Message
  NetQ := Network.Query (Base I i pub)
  NetR := Network.Reply (Base I i pub)
  partyInput := I.partyInput i pub
  partyOutput := I.partyOutput i pub
  networkQuery := I.realQuery i pub
  networkReply := I.realReply i pub
  route := NativeSenderReceipt.route
  writes := none

def pending (s : Snapshot (Short I i pub)) (q : Request) : Option (Item (Base I i pub)) :=
  (decoded (endpoint I i pub) q).bind (cut s.endpoint)

def stopped (s : Snapshot (Short I i pub)) (q : Request) : Bool :=
  (pending I i pub s q).isSome

section Bind

variable (G : O.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G))
variable (σ : Real.SenderTape ((I.routines i pub).bind G)) (b : Bool)

theorem before_route (s : Short I i pub)
    (q : Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub)))
    (before : cut s q = none) :
    (I.real i {0} pub G).route (native ρ σ b s) q =
      Prod.map id (native ρ σ b) (route (P := Base I i pub) s q) := by
  let := I.group i
  let := I.eqKey i
  let : DecidableEq ((I.routines i pub).bind G).Challenge := I.eqChallenge i pub
  let Q := I.routines i pub
  change Prod.map (Q.reply G) id (Execution.real (Q.bind G) {0} (native ρ σ b s) (Q.command G q)) = _
  rw [route_agrees ρ σ b s _ ((command_cut Q G s q).trans before), ← command_route Q G s q]
  cases route (P := Q.bind G) s (Q.command G q)
  rfl

def live (s : Network.State ((I.routines i pub).bind G)) :
    Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub)) → Bool
  | .network .deliverToReceiver =>
    match s.receiver with
    | .waitChallenge .. | .waitPayloads _ => s.fromSender[s.nextToReceiver]?.isSome
    | _ => false
  | _ => false

theorem live_eq (s : Short I i pub)
    (cmd : Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub))) :
    live I i pub G (native ρ σ b s) cmd = (cut s cmd).isSome := by
  cases cmd with
  | honestParty | corruptParty => rfl
  | network req =>
    cases req with
    | deliverToReceiver => cases h : s.phase <;> simp [live,cut,due,native,receiver,h] <;> rfl
    | _ => rfl

def nativeStop (s : Cursor O i (Network.State ((I.routines i pub).bind G))) (q : Request) : Bool :=
  ((decoded (I.real i {0} pub G) q).map (live I i pub G s.endpoint)).getD false

variable (Z A : Controller O) {R : Type} [Fintype R]

theorem replay_at (fuel : ℕ) (s : Snapshot (Short I i pub)) :
    run (R := R) Z A (I.real i {0} pub G) (I.publicWord i {0} pub) (nativeStop I i pub G) fuel
        (cursorMap (native ρ σ b) (s.restore G)) =
      NativeCutMap.map (leafMap (native ρ σ b))
        (run Z A (endpoint I i pub) (I.publicWord i {0} pub)
          (fun s q => stopped I i pub (Snapshot.capture s) q) fuel (s.restore G)) := by
  apply run_map (I.real i {0} pub G) (route (P := Base I i pub)) (native ρ σ b) Z A (I.publicWord i {0} pub)
  · intro c q
    change ((decoded (endpoint I i pub) q).map (live I i pub G (native ρ σ b c.endpoint))).getD false =
      ((decoded (endpoint I i pub) q).bind (cut c.endpoint)).isSome
    cases h : decoded (endpoint I i pub) q with
    | none => rfl
    | some cmd => exact live_eq I i pub G ρ σ b c.endpoint cmd
  · intro t q off cmd h
    apply before_route
    change decoded (endpoint I i pub) q = some cmd at h
    change ((decoded (endpoint I i pub) q).bind (cut t.endpoint)).isSome = false at off
    rw [h] at off
    change (cut t.endpoint cmd).isSome = false at off
    cases h : cut t.endpoint cmd <;> simp_all

/-- Once closed, the receiver changes no private state. Its pending output
is consumed by the usual honest poll and its public logs remain readable. -/
theorem closed_accept (s : Snapshot (Short I i pub)) (closed : s.endpoint.phase = .closed)
    (v : World Z A (R := R) i) :
    LocalUC.accept Z A (endpoint I i pub) (I.publicWord i {0} pub) (s.restore G) v =
      LocalUC.accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (cursorMap (native ρ σ b) (s.restore G)) v := by
  let M := endpoint I i pub
  let N := I.real i {0} pub G
  let Closed := {t : Short I i pub // t.phase = .closed}
  let r : Route (U := Closed) M := fun t q =>
    ((M.route t.val q).1,
      ⟨(M.route t.val q).2,(route_phase t.val q).trans t.property⟩)
  let c : Cursor O i Closed := cursorMap (fun _ => ⟨s.endpoint,closed⟩) (s.restore G)
  let f (t : Closed) := native ρ σ b t.val
  have same : ∀ t q, M.route t.val q = Prod.map id Subtype.val (r t q) := fun _ _ => rfl
  have model : ∀ t q, N.route (f t) q = Prod.map id f (r t q) := by
    intro t q
    apply before_route I i pub G ρ σ b
    cases q with
    | honestParty | corruptParty => rfl
    | network q => cases q <;> simp [cut,due,t.property]
  exact (accept_map M r Subtype.val same Z A _ c v).trans (accept_map N r f model Z A _ c v).symm

end Bind

section First

variable {Keys Qry Val Pad : ℕ → Type}
  [∀ j, Fintype (Keys j)] [∀ j, Nonempty (Keys j)] [∀ j, Fintype (Val j)] [∀ j, Nonempty (Val j)]
variable (D : ProofDomains.Family Keys Qry Val Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)
variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G))
variable (σ : Real.SenderTape ((I.routines i pub).bind G)) (b : Bool)

theorem install_sent (s : Snapshot (SenderBeforeChoice.Short I i pub)) (t : Real.Branches (I.K i)) :
    NativeSenderChoiceFlight.install D i I pub G ρ σ G s (.sent b t) =
      cursorMap (native ρ σ b) ((firstSnapshot I i pub s t).restore G) := by
  cases ρ
  cases σ
  simp [NativeSenderChoiceFlight.install, SenderProgramming.resumeFlight, firstSnapshot, first,
    Snapshot.restore, cursorMap, native, receiver, SenderBeforeChoice.native]
  congr 1
  exact (Array.map_singleton
    (f := ReceiverBeforeFlight.unpack (P := (I.routines i pub).bind G)) (a := .inl t)).symm

theorem install_collision (s : Snapshot (SenderBeforeChoice.Short I i pub)) :
    NativeSenderChoiceFlight.install D i I pub G ρ σ G s (.abort b) =
      cursorMap (native ρ σ b) ((collisionSnapshot I i pub s).restore G) := by
  cases ρ
  cases σ
  simp [NativeSenderChoiceFlight.install, SenderProgramming.resumeFlight, collisionSnapshot,
    Snapshot.restore, cursorMap, native, receiver, SenderBeforeChoice.native]
  congr 1
  exact Array.map_empty.symm

end First

end EchoOT.NativeSenderReceipt
