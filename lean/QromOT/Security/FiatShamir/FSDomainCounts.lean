import QromOT.Security.FiatShamir.FSDispatch
import QromOT.Security.FiatShamir.FSPacketHashTest
import QromOT.Efficiency.Cost.WireBudget

/-! # Per-domain query counts of the four-round batch OT

The four random-oracle domains of the four-round protocol are the main table, the packet
hash, the first-message hash and the Fiat–Shamir challenge oracle. `domCost d` charges one
for each call that the linked adversary and environment make to domain `d` and nothing for
any other port, so `DomainBudget A Z κ z C Q` says that the linked program makes at most
`Q d` calls to domain `d`, separately for each `d`.

The second part counts the calls that reach the oracle backends inside the two MLWE tests,
`Q̂_d`. These include the internal reads of the honest controller. They are stated at the
cut between the controller and the backends, the place where the backends are replaced.
Internal calls are added to `Q_d`; nothing else is charged to a domain.
-/
noncomputable section
namespace QromOT.BatchOT.FS.Domains
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open OracleComp (IsCostBounded IsCostBoundedPot)
variable {P : Params}

/-! ### The four domains and their charges -/

/-- The four random-oracle domains: main table, packet hash, first-message hash and
Fiat–Shamir challenge oracle. -/
inductive Dom4
  | main | packet | first | challenge
  deriving DecidableEq

/-- One for a coherent query of the domain's port, zero for every other network query. -/
def Dom4.charge (d : Dom4) (q : Query P) : ℕ :=
  match d, q with
  | .main, .main => 1
  | .packet, .bind => 1
  | .first, .first => 1
  | .challenge, .challenge => 1
  | _, _ => 0

/-- A charge on network queries, as a cost on the routed ports of the linked program. Party
inputs and routed inputs of corrupted parties cost zero. -/
def routedCharge (c : Query P → ℕ) : SenderSim.RPort P → ℕ
  | .inr (.inr q) => c q
  | _ => 0

/-- The indicator of one oracle domain on the routed ports. -/
def domCost (d : Dom4) : SenderSim.RPort P → ℕ := routedCharge d.charge

/-- The linked adversary and environment of the execution with corrupted set `C`. -/
abbrev linked {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L)
    (κ : ℕ) (z : List Bool) (C : Finset (Fin 2)) :=
  (((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z)

/-- Per-domain query budget `Q` of the linked adversary and environment, one count per domain. -/
structure DomainBudget {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (C : Finset (Fin 2)) (Qd : Dom4 → ℕ) : Prop where
  bound : ∀ d, IsCostBounded (portCost (domCost d)) (linked A Z κ z C) (Qd d)

theorem charge_le_one (d : Dom4) (q : Query P) : d.charge q ≤ 1 := by
  cases d <;> cases q <;> simp [Dom4.charge]

theorem domCost_le_one (d : Dom4) (p : SenderSim.RPort P) : domCost d p ≤ 1 := by
  rcases p with _ | _ | q
  · exact Nat.zero_le 1
  · exact Nat.zero_le 1
  · exact charge_le_one d q

theorem domCost_main : domCost (P := P) .main = ReceiverExchange.outerPrice true := by
  funext p
  rcases p with _ | _ | q
  · rfl
  · rfl
  · cases q <;> rfl

theorem domCost_packet : domCost (P := P) .packet = ReceiverExchange.outerPrice false := by
  funext p
  rcases p with _ | _ | q
  · rfl
  · rfl
  · cases q <;> rfl

theorem domCost_packet_routed : domCost (P := P) .packet = routedBindCost := by
  funext p
  rcases p with _ | _ | q
  · rfl
  · rfl
  · cases q <;> rfl

/-- **The old budget is a per-domain budget.** Polynomial call budgets of the adversary and the
environment bound every domain by the total-call count `countPoly`. -/
theorem domainBudget_of_polyBounded {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) {pA pZ : Polynomial ℕ} (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) (C : Finset (Fin 2)) :
    DomainBudget A Z κ z C (fun _ => (countPoly pA pZ).eval κ) :=
  ⟨fun d => isCostBounded_portCost_exec hA hZ (domCost_le_one d) κ C z⟩

/-! ### The corrupt-sender key test

The four backends of `KeyMemory.kernel` are imported by `sampleMachine` on the ports `FourL`.
The program handed to them is `((sampleMachine keyS ch).host _).link (caller A Z κ z)`, the
program in `KeyMemory.linked_packet_queries`. -/

/-- The imported ports of the key test's receiver controller, one per domain. -/
abbrev FourIdx (P : Params) := (Port P.Addr ⊕ Port P.Packet) ⊕ (Port P.Flight1 ⊕ Port (Digests P))

/-- The indicator of one domain's backend port. Classical reads and coherent queries cost one. -/
def fourCost : Dom4 → FourIdx P → ℕ
  | .main, .inl (.inl _) => 1
  | .packet, .inl (.inr _) => 1
  | .first, .inr (.inl _) => 1
  | .challenge, .inr (.inr _) => 1
  | _, _ => 0

/-- Zero on the main table, one elsewhere: a bound for the three hash domains. -/
private def offMain : FourIdx P → ℕ
  | .inl (.inl _) => 0
  | _ => 1

private theorem fourCost_le_offMain (d : Dom4) (hd : d ≠ .main) (i : FourIdx P) :
    fourCost d i ≤ offMain i := by
  cases d <;> rcases i with (_ | _) | (_ | _) <;> simp_all [fourCost, offMain]

theorem fourCost_packet : fourCost (P := P) .packet = KeyMemory.packetCost := by
  funext i
  rcases i with (_ | _) | (_ | _) <;> rfl

/-- The cost of the calls to domain `d`'s backend, on the key test's imported ports. -/
abbrev fcost (P : Params) (V : Type) (d : Dom4) :=
  portCost (WZ := V) (LE := KeyMemory.FourL P) (fourCost (P := P) d)

private theorem portCost_le {V : Type} {c c' : FourIdx P → ℕ} (h : ∀ i, c i ≤ c' i) :
    ∀ x, portCost (WZ := V) (LE := KeyMemory.FourL P) c x ≤ portCost (WZ := V) (LE := KeyMemory.FourL P) c' x := by
  rintro (_ | _ | ⟨i, _⟩)
  · exact le_rfl
  · exact le_rfl
  · exact h i

/-- A charge on the cut ports of the key test. -/
def cutCharge (c : Query P → ℕ) : CutPort P → ℕ
  | .inr q => c q
  | _ => 0

private def portCharge {W : Type} {ι : Type} {L : ι → Type} (c : ι → ℕ) :
    QOp W ⊕ (Σ q, L q ↪ W) → ℕ
  | .inl _ => 0
  | .inr ⟨q,_⟩ => c q

/-- Routing the corrupted sender's ports changes no network query, so every charge on network
queries is preserved, as `senderCost` shows for the packet charge. -/
theorem caller_cost {W α : Type} (c : Query P → ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RoutedReply P)) α) {q : ℕ}
    (h : IsCostBounded (portCost (routedCharge c)) Z q) :
    IsCostBounded (portCost (cutCharge c)) (ProbOracleComp.simulate senderCall Z) q := by
  have eqCost {ι : Type} {L : ι → Type} (c : ι → ℕ) : portCost (WZ := W) (LE := L) c =
      Sum.elim (fun _ => 0) (portCharge c) := by funext x; rcases x with j | op | p <;> rfl
  rw [eqCost] at h ⊢
  refine ProbOracleComp.isCostBounded_simulate (fun x => ?_) h
  rcases x with op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | x),e⟩
  · exact IsCostBounded.query _
  · by_cases hi : i = 0 <;> simp only [senderCall,hi,↓reduceIte]
    · exact IsCostBounded.pure _ _
    · exact IsCostBounded.query _
  · by_cases hi : i = 0 <;> simp only [senderCall,hi,↓reduceIte]
    · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
    · exact IsCostBounded.pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)

section Sender
open KeyMemory

/-- The receiver is activated by a delivery to it or by an injection in the sender's name. -/
def recvAct : Query P → ℕ
  | .deliver i => if i = 1 then 1 else 0
  | .inject i _ => if i = 0 then 1 else 0
  | _ => 0

/-- The receiver activations of the linked program. -/
def actCost : SenderSim.RPort P → ℕ := routedCharge recvAct

private theorem list_free {V : Type} (w : Write P) (l : List P.Addr) (T : P.Table) :
    IsCostBounded (portCost (WZ := V) (LE := FourL P) offMain)
      (ProbOracleComp.simulate (core w) (readList l T)) 0 := by
  induction l generalizing T with
  | nil => exact .pure _ _
  | cons x xs ih =>
    simp only [readList, ProbOracleComp.simulate_bind, readMain, ProbOracleComp.simulate_query, core]
    cases e : w x <;> simp only [pure_bind]
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => ih _
    · exact ih _

private theorem eval_free {V β : Type} (d : Dom4) (hd : d ≠ .main) (w : Write P) (T : P.Table)
    (u : Finset P.Addr) (v : P.Table → Finset P.Addr) (f : P.Table → β) :
    IsCostBounded (fcost P V d) (ProbOracleComp.simulate (core w) (readEval T u v f)) 0 := by
  refine IsCostBounded.of_le ?_ (portCost_le (fourCost_le_offMain d hd))
  simp only [readEval,readSet,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure]
  exact (list_free w _ _).bind (m := 0) fun _ =>
    (list_free w _ _).bind (m := 0) fun _ => .pure _ _

private theorem free_then {ι α β : Type} {spec : ι → Type} {c : ι → ℕ}
    {p : OracleComp spec α} {f : α → OracleComp spec β} {Φ : β → ℕ} {n : ℕ}
    (hp : IsCostBounded c p 0) (hf : ∀ a, IsCostBoundedPot c Φ (f a) n) :
    IsCostBoundedPot c Φ (p >>= f) n := by
  simpa using (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0) hp (fun _ => le_rfl)).bind
    (m := n) (fun a => by simpa using hf a)

/-- The single first-message lookup is made when the receiver starts. -/
def firstLeft (s : Memory P) : ℕ := match s.phase with
  | .start => 1
  | _ => 0

/-- The single challenge lookup is made during the one response check. -/
def challengeLeft (s : Memory P) : ℕ := match s.phase with
  | .start | .checking _ => 1
  | _ => 0

theorem partyCall_phase (i : Fin 2) (x : BatchInput P) (s : Memory P) :
    (partyCall i x s).2.phase = s.phase := by
  by_cases h : i = 0
  · simp [partyCall,h]
  · cases x with
    | send => simp [partyCall,h]
    | choose => cases hc : s.choice <;> simp [partyCall,h,hc]
    | query => cases hp : s.phase <;> simp [partyCall,h,hp]

private theorem tick_first {V : Type} [Nonempty P.Table] (w : Write P) (b : Bool) (s : Memory P) :
    IsCostBoundedPot (fcost P V .first) (fun x => firstLeft x.2) (tickQ w b s) (firstLeft s) := by
  obtain ⟨r,k,c,ph,fromR,fromS⟩ := s
  cases ph with
  | done => exact .pure _ _ le_rfl
  | start =>
    cases b with
    | false => exact .pure _ _ le_rfl
    | true => exact .query_bind (n := 0) fun _ => .pure _ _ le_rfl
  | checking d =>
    cases fromS with
    | none => exact .pure _ _ le_rfl
    | some m =>
      cases m <;> try exact .pure _ _ le_rfl
      cases c with
      | none => exact .pure _ _ le_rfl
      | some σ =>
        simp only [tickQ,tick,Option.isNone_some,Bool.false_eq_true,ite_false,atResponse,
          receiverOnQ,ProbOracleComp.simulate_bind,readBind,ProbOracleComp.simulate_query,core,
          bind_assoc]
        apply IsCostBoundedPot.query_bind (n := 0)
        intro h
        apply IsCostBoundedPot.query_bind (n := 0)
        intro ρ
        apply IsCostBoundedPot.query_bind (n := 0)
        intro h'
        apply free_then (eval_free .first (by decide) _ _ _ _ _)
        intro lab
        cases lab <;> exact .pure _ _ le_rfl
  | waiting lab =>
    cases fromS with
    | none => exact .pure _ _ le_rfl
    | some m =>
      cases m <;> try exact .pure _ _ le_rfl
      cases c with
      | none => exact .pure _ _ le_rfl
      | some σ =>
        simp only [tickQ,tick,atPayload,receiverOnQ,ProbOracleComp.simulate_bind,bind_assoc]
        apply free_then (eval_free .first (by decide) _ _ _ _ _)
        intro out
        cases out <;> exact .pure _ _ le_rfl

private theorem tick_challenge {V : Type} [Nonempty P.Table] (w : Write P) (b : Bool) (s : Memory P) :
    IsCostBoundedPot (fcost P V .challenge) (fun x => challengeLeft x.2) (tickQ w b s) (challengeLeft s) := by
  obtain ⟨r,k,c,ph,fromR,fromS⟩ := s
  cases ph with
  | done => exact .pure _ _ le_rfl
  | start =>
    cases b with
    | false => exact .pure _ _ le_rfl
    | true => exact .query_bind (n := 1) fun _ => .pure _ _ le_rfl
  | checking d =>
    cases fromS with
    | none => exact .pure _ _ le_rfl
    | some m =>
      cases m <;> try exact .pure _ _ le_rfl
      cases c with
      | none => exact .pure _ _ le_rfl
      | some σ =>
        simp only [tickQ,tick,Option.isNone_some,Bool.false_eq_true,ite_false,atResponse,
          receiverOnQ,ProbOracleComp.simulate_bind,readBind,ProbOracleComp.simulate_query,core,
          bind_assoc]
        apply IsCostBoundedPot.query_bind (n := 1)
        intro h
        apply IsCostBoundedPot.query_bind (n := 0)
        intro ρ
        apply IsCostBoundedPot.query_bind (n := 0)
        intro h'
        apply free_then (eval_free .challenge (by decide) _ _ _ _ _)
        intro lab
        cases lab <;> exact .pure _ _ le_rfl
  | waiting lab =>
    cases fromS with
    | none => exact .pure _ _ le_rfl
    | some m =>
      cases m <;> try exact .pure _ _ le_rfl
      cases c with
      | none => exact .pure _ _ le_rfl
      | some σ =>
        simp only [tickQ,tick,atPayload,receiverOnQ,ProbOracleComp.simulate_bind,bind_assoc]
        apply free_then (eval_free .challenge (by decide) _ _ _ _ _)
        intro out
        cases out <;> exact .pure _ _ le_rfl

/-- One activation of the key test's network port: the domain's own query costs one, a
receiver activation may spend the remaining first-message lookup. -/
theorem net_first [Nonempty P.Table] (w : Write P) (q : Query P) (s : Memory P) :
    IsCostBoundedPot (fcost P (Empty ⊕ lend P q) .first) (fun x => firstLeft x.2)
      (net w q s) (Dom4.first.charge q + firstLeft s) := by
  cases q with
  | read => exact .pure _ _ (Nat.le_add_left _ _)
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · exact .pure _ _ (Nat.le_add_left _ _)
    · simp only [net,show (1 : Fin 2) ≠ 0 by decide,ite_false]
      exact (tick_first w true s).mono (Nat.le_add_left _ _)
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · simp only [net,ite_true]
      exact (tick_first w false {s with fromSender := some m}).mono (Nat.le_add_left _ _)
    · exact .pure _ _ (Nat.le_add_left _ _)
  | main =>
    simp only [net, core, bind_assoc]
    exact .query_bind fun _ => .query_bind fun _ => .pure _ _ (Nat.le_add_left _ _)
  | bind =>
    simp only [net, core]
    exact .query_bind fun _ => .pure _ _ (Nat.le_add_left _ _)
  | first =>
    have h : IsCostBoundedPot (fcost P (Empty ⊕ lend P .first) .first) (fun x => firstLeft x.2)
        (net w .first s) (firstLeft s + 1) := .query_bind fun _ => .pure _ _ le_rfl
    exact h.mono (by simp only [Dom4.charge]; omega)
  | challenge =>
    simp only [net]
    exact .query_bind fun _ => .pure _ _ (Nat.le_add_left _ _)

theorem net_challenge [Nonempty P.Table] (w : Write P) (q : Query P) (s : Memory P) :
    IsCostBoundedPot (fcost P (Empty ⊕ lend P q) .challenge) (fun x => challengeLeft x.2)
      (net w q s) (Dom4.challenge.charge q + challengeLeft s) := by
  cases q with
  | read => exact .pure _ _ (Nat.le_add_left _ _)
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · exact .pure _ _ (Nat.le_add_left _ _)
    · simp only [net,show (1 : Fin 2) ≠ 0 by decide,ite_false]
      exact (tick_challenge w true s).mono (Nat.le_add_left _ _)
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · simp only [net,ite_true]
      exact (tick_challenge w false {s with fromSender := some m}).mono (Nat.le_add_left _ _)
    · exact .pure _ _ (Nat.le_add_left _ _)
  | main =>
    simp only [net, core, bind_assoc]
    exact .query_bind fun _ => .query_bind fun _ => .pure _ _ (Nat.le_add_left _ _)
  | bind =>
    simp only [net, core]
    exact .query_bind fun _ => .pure _ _ (Nat.le_add_left _ _)
  | first =>
    simp only [net]
    exact .query_bind fun _ => .pure _ _ (Nat.le_add_left _ _)
  | challenge =>
    have h : IsCostBoundedPot (fcost P (Empty ⊕ lend P .challenge) .challenge) (fun x => challengeLeft x.2)
        (net w .challenge s) (challengeLeft s + 1) := .query_bind fun _ => .pure _ _ le_rfl
    exact h.mono (by simp only [Dom4.charge]; omega)

theorem splitCost {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (WZ := V) (LE := L) c = Sum.elim (fun _ => 0) (portCharge c) := by
  funext x; rcases x with j | op | p <;> rfl

/-- Each call of the receiver's read program reaches the main backend at most once: a
programmed cell is answered locally, a coherent main query is one backend call and one gate. -/
theorem core_main {V α : Type} (w : Write P) {p : ProbOracleComp (ROPorts P V) α} {n : ℕ}
    (hp : OracleComp.IsQueryBounded p n) :
    IsCostBounded (fcost P V .main) (ProbOracleComp.simulate (core w) p) n := by
  show IsCostBounded (portCost (WZ := V) (LE := FourL P) (fourCost .main)) _ _
  rw [splitCost]
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 1) (fun x => ?_) ?_
  · rw [← splitCost]
    rcases x with op | ⟨i,e⟩
    · exact (IsCostBounded.query _).mono (Nat.zero_le _)
    · cases i with
      | mainQuery => exact (IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.query _
      | mainRead x =>
        cases hw : w x <;> simp only [core,hw]
        · exact IsCostBounded.query _
        · exact .pure _ _
      | bindRead | bindQuery => exact (IsCostBounded.query _).mono (Nat.zero_le _)
  · exact hp.of_le fun x => by rcases x with _ | _ <;> simp

/-- One receiver activation reads the main table at most `reads P` times. -/
private theorem tick_main {V : Type} [Nonempty P.Table] (w : Write P) (b : Bool) (s : Memory P) :
    IsCostBounded (fcost P V .main) (tickQ w b s) (Compact.ActiveReduction.reads P) := by
  have rx (r : RState P) (f : Flight P) := core_main (V := V) w (Compact.ActiveReduction.honest_bound (V := V) r f)
  obtain ⟨r,k,c,ph,fromR,fromS⟩ := s
  cases ph with
  | done => exact .pure _ _
  | start =>
    cases b with
    | false => exact .pure _ _
    | true =>
      have h : IsCostBounded (fcost P V .main) (tickQ w true ⟨r,k,c,.start,fromR,fromS⟩) (0 + 0) :=
        (IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _
      exact h.mono (Nat.zero_le _)
  | waiting lab =>
    cases fromS with
    | none => exact .pure _ _
    | some m =>
      cases m <;> try exact .pure _ _
      exact ((rx _ _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)
  | checking d =>
    cases fromS with
    | none => exact .pure _ _
    | some m =>
      cases m <;> try exact .pure _ _
      cases c with
      | none => exact .pure _ _
      | some choice =>
        unfold tickQ tick
        dsimp only [Option.isNone_some,Bool.false_eq_true,ite_false]
        rename_i f
        have hb : IsCostBounded (fcost P V .main) (bindRead (V := V) f.1) 0 := IsCostBounded.query _
        have hc (a : Digests P) : IsCostBounded (fcost P V .main) (challengeRead (V := V) a) 0 :=
          IsCostBounded.query _
        exact (hb.bind (m := 0 + (Compact.ActiveReduction.reads P + 0)) (fun h =>
          (hc (d,h)).bind (m := Compact.ActiveReduction.reads P + 0) fun ρ =>
            (rx _ _).bind (m := 0) fun _ => IsCostBounded.pure _ _)).mono (by omega)

/-- The main-table charge of one network activation: its own coherent main query, and
`reads P` for every receiver activation. -/
def mainCut (P : Params) (q : Query P) : ℕ :=
  Dom4.main.charge q + Compact.ActiveReduction.reads P * recvAct q

theorem net_main [Nonempty P.Table] (w : Write P) (q : Query P) (s : Memory P) :
    IsCostBounded (fcost P (Empty ⊕ lend P q) .main) (net w q s) (mainCut P q) := by
  cases q with
  | read => exact .pure _ _
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · exact .pure _ _
    · simp only [net,show (1 : Fin 2) ≠ 0 by decide,ite_false]
      exact (tick_main w true s).mono (by simp [mainCut, recvAct, Dom4.charge])
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · simp only [net,ite_true]
      exact (tick_main w false {s with fromSender := some m}).mono (by simp [mainCut, recvAct, Dom4.charge])
    · exact .pure _ _
  | main =>
    simp only [net, core, bind_assoc]
    have h : IsCostBounded (fcost P (Empty ⊕ lend P .main) .main) (net w .main s) (1 + (0 + 0)) :=
      (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ _
    exact h.mono (by simp [mainCut, recvAct, Dom4.charge])
  | bind =>
    simp only [net, core]
    exact (IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _
  | first =>
    simp only [net]
    exact (IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _
  | challenge =>
    simp only [net]
    exact (IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _

private theorem scaleCost {ι α : Type} {spec : ι → Type} {cost : ι → ℕ}
    {program : OracleComp spec α} {n : ℕ} (h : IsCostBounded cost program n) (t : ℕ) :
    IsCostBounded (fun op => cost op * t) program (n * t) := by
  induction h with
  | pure => exact .pure _ _
  | liftBind q cont n _ ih =>
    simpa only [Nat.add_mul] using
      (IsCostBounded.liftBind (cost := fun op => cost op * t) q cont (n*t) ih)


variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- **First-message hash in the key test: `Q̂_f ≤ Q_f + 1`.** The receiver's single
lookup of its own key message is the only internal call. -/
theorem linked_first_queries {W α : Type} (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (cutCharge Dom4.first.charge)) Y q) :
    IsCostBounded (fcost P (W ⊕ Empty) .first) (((sampleMachine keyS ch).host W).link Y) (q + 1) := by
  apply QMachine.isCostBounded_host_link_of_pot (sampleMachine keyS ch) W
    (fun s => firstLeft s.2) 1 _ _ hY
  · intro s
    unfold firstLeft
    split <;> omega
  · rintro p ⟨d,s⟩
    apply IsCostBoundedPot.map
    rcases p with ⟨i,x⟩ | nq
    · apply IsCostBoundedPot.pure
      change firstLeft (partyCall i x s).2 ≤ 0 + firstLeft s
      unfold firstLeft
      rw [partyCall_phase]
      omega
    · exact net_first (d.write ch) nq s

/-- **FS challenge oracle in the key test: `Q̂_c ≤ Q_c + 1`.** The one response check reads
the challenge once; repeated deliveries cannot repeat it. -/
theorem linked_challenge_queries {W α : Type} (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (cutCharge Dom4.challenge.charge)) Y q) :
    IsCostBounded (fcost P (W ⊕ Empty) .challenge) (((sampleMachine keyS ch).host W).link Y) (q + 1) := by
  apply QMachine.isCostBounded_host_link_of_pot (sampleMachine keyS ch) W
    (fun s => challengeLeft s.2) 1 _ _ hY
  · intro s
    unfold challengeLeft
    split <;> omega
  · rintro p ⟨d,s⟩
    apply IsCostBoundedPot.map
    rcases p with ⟨i,x⟩ | nq
    · apply IsCostBoundedPot.pure
      change challengeLeft (partyCall i x s).2 ≤ 0 + challengeLeft s
      unfold challengeLeft
      rw [partyCall_phase]
      omega
    · exact net_challenge (d.write ch) nq s


/-- **Main table in the key test: `Q̂_m ≤ Q_m + reads P · Q_act`.** Each coherent main query is
one backend call. A receiver activation reads at most `reads P` unprogrammed cells. The
response check runs once, but a payload that fails to decode leaves the receiver waiting, so
each later activation may decode again: the internal reads are charged per receiver
activation `Q_act` (deliveries to the receiver and injections in the sender's name), not by a
constant. -/
theorem linked_main_queries {W α : Type} (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) {qm qa : ℕ}
    (hm : IsCostBounded (portCost (cutCharge Dom4.main.charge)) Y qm)
    (ha : IsCostBounded (portCost (cutCharge recvAct)) Y qa) :
    IsCostBounded (fcost P (W ⊕ Empty) .main) (((sampleMachine keyS ch).host W).link Y)
      (qm + Compact.ActiveReduction.reads P * qa) := by
  have hY : IsCostBounded (portCost (cutCharge (mainCut P))) Y (qm + Compact.ActiveReduction.reads P * qa) := by
    have h := hm.add (scaleCost ha (Compact.ActiveReduction.reads P))
    refine (h.of_le ?_).mono (by rw [Nat.mul_comm])
    rintro (_ | _ | ⟨(_ | q), _⟩)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp [portCost, cutCharge, mainCut, Nat.mul_comm]
  have h := QMachine.isCostBounded_host_link_of_pot (sampleMachine keyS ch) W
    (cI := fourCost .main) (fun _ => 0) 0 (fun _ => le_rfl) ?_ hY
  · simpa using h
  · rintro p ⟨d,s⟩
    apply IsCostBoundedPot.map
    rcases p with ⟨i,x⟩ | nq
    · exact .pure _ _ (Nat.zero_le _)
    · exact (IsCostBoundedPot.of_isCostBounded (m := 0) (net_main (d.write ch) nq s)
        (fun _ => le_rfl)).mono (by simp [cutCharge])

/-! #### At the actual key test -/

section Test
variable [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

/-- The calls to domain `d`'s backend in the key test, in terms of the per-domain budget `Q` of
the linked adversary and environment and, for the main table, its receiver activations `qa`. -/
def senderHat (P : Params) (Qd : Dom4 → ℕ) (qa : ℕ) : Dom4 → ℕ
  | .main => Qd .main + Compact.ActiveReduction.reads P * qa
  | .packet => Qd .packet + 2
  | .first => Qd .first + 1
  | .challenge => Qd .challenge + 1

/-- **`Q̂_d` for all four domains of the corrupt-sender key test**, at the cut between its
receiver controller and the four backends (`KeyMemory.kernel` before composition), for every
external MLWE challenge. The packet bound is `KeyMemory.test_packet_queries`. -/
theorem test_domain_queries (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge P) {Qd : Dom4 → ℕ} {qa : ℕ}
    (hQ : DomainBudget A Z κ z {0} Qd)
    (ha : IsCostBounded (portCost actCost) (linked A Z κ z {0}) qa) (d : Dom4) :
    IsCostBounded (fcost P _ d) (((sampleMachine keyS ch).host _).link (caller A Z κ z))
      (senderHat P Qd qa d) := by
  cases d with
  | main =>
    exact linked_main_queries keyS ch _ (caller_cost _ _ (hQ.bound .main)) (caller_cost _ _ ha)
  | packet =>
    have h := test_packet_queries keyS A Z κ z ch (q := Qd .packet)
      (by rw [← domCost_packet_routed]; exact hQ.bound .packet)
    rw [fcost, fourCost_packet]
    exact h
  | first => exact linked_first_queries keyS ch _ (caller_cost _ _ (hQ.bound .first))
  | challenge => exact linked_challenge_queries keyS ch _ (caller_cost _ _ (hQ.bound .challenge))

end Test

end Sender

/-! ### The passive test: first-message hash and FS challenge

In `PassiveReads.test` the first-message and challenge backends sit below the four-round
controller `PassiveReads.controller` (in `withCompressed`). The program handed to them is the
lifted controller linked with the linked adversary and environment. Its imported ports are the
party port, the six-round interface `InnerL` (passed on to the passive reduction) and the two
hash ports `OL`. -/

section PassiveHash
open PassiveReads

/-- Imported ports of the passive four-round controller: six-round interface, then the
first-message port and the challenge-patch port. -/
abbrev OLIdx (P : Params) := RoutedNetQ 2 (BatchInput P) (NetQ P) ⊕ (Port P.Flight1 ⊕ ChallengePatch.Patch P)

/-- The indicator of the first-message or challenge port of the passive controller. -/
def olCost : Dom4 → OLIdx P → ℕ
  | .first, .inr (.inl _) => 1
  | .challenge, .inr (.inr _) => 1
  | _, _ => 0

/-- A cost on a lifted machine's imports: the passed-through party port costs nothing. -/
def liftC {ι : Type} (c : ι → ℕ) : (Fin 2 × BatchInput P) ⊕ ι → ℕ
  | .inl _ => 0
  | .inr i => c i

/-- Lifting the imports keeps each call, so port costs and potentials are kept. -/
theorem pot_liftImports {ιL ιR β V : Type} {LL L : ιL → Type} {LR R : ιR → Type}
    {c : ιL ⊕ ιR → ℕ} {cR : ιR → ℕ} (hc : ∀ g, c (.inr g) = cR g) {Φ : β → ℕ}
    {program : ProbOracleComp (QPorts V LR R) β} {n : ℕ}
    (h : IsCostBoundedPot (portCost (LE := LR) (WZ := V) cR) Φ program n) :
    IsCostBoundedPot (portCost (LE := Sum.elim LL LR) (WZ := V) c) Φ
      (ProbOracleComp.simulate (liftImports LL L) program) n := by
  induction h with
  | pure a n h => exact .pure a n h
  | liftBind q cont n _ ih =>
    rw [ProbOracleComp.simulate_bind]
    rcases q with k | op | ⟨g, e⟩
    · have hq : ProbOracleComp.simulate (liftImports LL L (LR := LR) (R := R) (V := V))
          (OracleComp.query (spec := probOracleSpec (QPorts V LR R)) (Sum.inl k)) =
          OracleComp.query (spec := probOracleSpec (QPorts V (Sum.elim LL LR) (L ⊕ₒ R))) (Sum.inl k) :=
        OracleComp.substitute_query _ _
      rw [hq]
      exact .liftBind (Sum.inl k) _ n ih
    · have hq : ProbOracleComp.simulate (liftImports LL L (LR := LR) (R := R) (V := V))
          (OracleComp.query (spec := probOracleSpec (QPorts V LR R)) (Sum.inr (Sum.inl op))) =
          OracleComp.query (spec := probOracleSpec (QPorts V (Sum.elim LL LR) (L ⊕ₒ R)))
            (Sum.inr (Sum.inl op)) :=
        OracleComp.substitute_query _ _
      rw [hq]
      exact .liftBind (Sum.inr (Sum.inl op)) _ n ih
    · have hq : ProbOracleComp.simulate (liftImports LL L (LR := LR) (R := R) (V := V))
          (OracleComp.query (spec := probOracleSpec (QPorts V LR R))
            (Sum.inr (Sum.inr (⟨g, e⟩ : Σ g, LR g ↪ V)))) =
          OracleComp.query (spec := probOracleSpec (QPorts V (Sum.elim LL LR) (L ⊕ₒ R)))
            (Sum.inr (Sum.inr (⟨.inr g, e⟩ : Σ g, Sum.elim LL LR g ↪ V))) :=
        OracleComp.substitute_query _ _
      rw [hq]
      have := IsCostBoundedPot.liftBind (spec := probOracleSpec (QPorts V (Sum.elim LL LR) (L ⊕ₒ R)))
        (cost := portCost (LE := Sum.elim LL LR) (WZ := V) c) (Φ := Φ)
        (Sum.inr (Sum.inr (⟨.inr g, e⟩ : Σ g, Sum.elim LL LR g ↪ V))) _ n (fun a => ih a)
      have hg : portCost (LE := Sum.elim LL LR) (WZ := V) c (Sum.inr (Sum.inr ⟨.inr g, e⟩)) =
          portCost (LE := LR) (WZ := V) cR (Sum.inr (Sum.inr ⟨g, e⟩)) := hc g
      rw [hg] at this
      exact this

private abbrev ocost (P : Params) (V : Type) (d : Dom4) :=
  portCost (WZ := V) (LE := Sum.elim (ReceiverExchange.InnerL P) (OL P)) (olCost (P := P) d)

/-- The six-round interface carries no hash call. -/
private theorem inner_free {V α : Type} (d : Dom4) (p : ProbOracleComp (ReceiverExchange.Ports P V) α) :
    IsCostBounded (ocost P V d) (inner p) 0 := by
  rw [ocost, splitCost]
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0) (fun x => ?_)
    (IsCostBounded.of_forall_cost_eq_zero (fun x => by rcases x with _ | _ <;> rfl) p)
  rw [← splitCost]
  rcases x with op | ⟨i, w⟩
  · exact IsCostBounded.query _
  · cases d <;> exact IsCostBounded.query _

/-- At most one first-message lookup, when the cache is filled. -/
def cacheLeft : PassiveReads.Cache P → ℕ
  | none => 1
  | some _ => 0

theorem cacheLeft_le (c : PassiveReads.Cache P) : cacheLeft c ≤ 1 := by
  cases c <;> simp [cacheLeft]

private theorem prepare_first {V : Type} (c : PassiveReads.Cache P) :
    IsCostBounded (ocost P V .first) (prepare c) (cacheLeft c) := by
  cases c with
  | some s => exact .pure _ _
  | none =>
    have h : IsCostBounded (ocost P V .first) (prepare (V := V) none) (0 + 1) := by
      refine (inner_free .first _).bind fun p => ?_
      cases p with
      | none => exact .pure _ _
      | some p => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
    simpa [cacheLeft] using h

private theorem prepare_challenge {V : Type} (c : PassiveReads.Cache P) :
    IsCostBounded (ocost P V .challenge) (prepare c) 0 := by
  cases c with
  | some s => exact .pure _ _
  | none =>
    refine (inner_free .challenge _).bind (m := 0) fun p => ?_
    cases p with
    | none => exact .pure _ _
    | some p => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem net_hash (d : Dom4) (hd : d = .first ∨ d = .challenge) (q : Query P) (s : Small P) :
    IsCostBounded (ocost P (Empty ⊕ lend P q) d) (PassiveReads.net q s) (d.charge q) := by
  cases q with
  | deliver i => exact (inner_free d _).mono (Nat.zero_le _)
  | read i => exact .pure _ _
  | inject i m => exact .pure _ _
  | main => exact (inner_free d _).mono (Nat.zero_le _)
  | bind => exact (inner_free d _).mono (Nat.zero_le _)
  | first =>
    rcases hd with rfl | rfl
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
  | challenge =>
    rcases hd with rfl | rfl
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem cached_first (q : Query P) (c : PassiveReads.Cache P) :
    IsCostBoundedPot (ocost P (Empty ⊕ lend P q) .first) (fun x => cacheLeft x.2)
      (cached q c) (Dom4.first.charge q + cacheLeft c) := by
  have h : IsCostBoundedPot (ocost P (Empty ⊕ lend P q) .first) (fun x => cacheLeft x.2)
      (cached q c) ((0 + cacheLeft c) + (0 + Dom4.first.charge q)) := by
    unfold cached
    exact (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0) (prepare_first c)
      (fun _ => le_rfl)).bind (m := 0 + Dom4.first.charge q) fun s =>
        IsCostBoundedPot.bind (Φ := fun x : ReceiverExchange.OuterRep P × PassiveReads.Cache P => cacheLeft x.2) (m := 0)
          (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0)
            (net_hash .first (.inl rfl) q s) (fun _ => le_rfl)) fun x => by
            obtain ⟨r, t⟩ := x
            exact .pure _ _ (Nat.zero_le _)
  exact h.mono (by omega)

private theorem cached_challenge (q : Query P) (c : PassiveReads.Cache P) :
    IsCostBounded (ocost P (Empty ⊕ lend P q) .challenge) (cached q c) (Dom4.challenge.charge q) := by
  have h : IsCostBounded (ocost P (Empty ⊕ lend P q) .challenge) (cached q c)
      (0 + (Dom4.challenge.charge q + 0)) := by
    unfold cached
    exact (prepare_challenge c).bind (m := Dom4.challenge.charge q + 0) fun s =>
      (net_hash .challenge (.inr rfl) q s).bind (m := 0) fun x => by
        obtain ⟨r, t⟩ := x
        exact .pure _ _
  exact h.mono (by omega)

/-- **First-message hash in the passive test: `Q̂_f ≤ Q_f + 1`.** The controller reads the
honest key message's digest once, when it fills its cache; every other first-message call is a
coherent query of the adversary or environment. -/
theorem passive_first_queries {W α : Type}
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (ReceiverExchange.RSpec4 P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (domCost .first)) Y q) :
    IsCostBounded (portCost (liftC (olCost .first)))
      ((((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Y)
      (q + 1) := by
  apply QMachine.isCostBounded_host_link_of_pot
    ((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) W
    (cI := liftC (olCost .first)) (fun s => cacheLeft s) 1 (fun s => cacheLeft_le s) _ hY
  intro p s
  rcases p with ⟨i,x⟩ | a | q
  · erw [QMachine.liftRight_handle_inl]
    apply IsCostBoundedPot.map
    refine IsCostBoundedPot.mono (n := cacheLeft s + 0)
      (IsCostBoundedPot.of_isCostBounded (m := cacheLeft s) ?_ (fun _ => le_rfl)) ?_
    · exact IsCostBounded.query _
    · show cacheLeft s + 0 ≤ 0 + cacheLeft s
      omega
  · exact .pure _ _ (Nat.le_add_left _ _)
  · erw [QMachine.liftRight_handle_inr]
    exact pot_liftImports (fun _ => rfl) (cached_first q s)

/-- **FS challenge oracle in the passive test: `Q̂_c ≤ Q_c`.** The passive controller makes no
challenge call of its own; the prescribed answer is held in the patch, not looked up. -/
theorem passive_challenge_queries {W α : Type}
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (ReceiverExchange.RSpec4 P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (domCost .challenge)) Y q) :
    IsCostBounded (portCost (liftC (olCost .challenge)))
      ((((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Y)
      q := by
  rw [← Nat.add_zero q]
  apply QMachine.isCostBounded_host_link_of_pot
    ((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) W
    (cI := liftC (olCost .challenge)) (fun _ => 0) 0 (fun _ => le_rfl) _ hY
  intro p s
  rcases p with ⟨i,x⟩ | a | q
  · erw [QMachine.liftRight_handle_inl]
    apply IsCostBoundedPot.map
    refine IsCostBoundedPot.mono (n := 0 + 0)
      (IsCostBoundedPot.of_isCostBounded (m := 0) ?_ (fun _ => le_rfl)) ?_
    · exact IsCostBounded.query _
    · show 0 + 0 ≤ 0 + 0
      omega
  · exact .pure _ _ (Nat.zero_le _)
  · erw [QMachine.liftRight_handle_inr]
    refine pot_liftImports (fun _ => rfl) ?_
    exact (IsCostBoundedPot.of_isCostBounded (m := 0) (cached_challenge q s) (fun _ => le_rfl)).mono
      (by show 0 + Dom4.challenge.charge q ≤ Dom4.challenge.charge q + 0; omega)

end PassiveHash

/-! ### The passive test: main table and packet hash

The main and packet backends of `PassiveReads.test` sit below the six-round passive reduction
`Compact.PassiveReduction.controller` (in `Compact.Dispatch.redSel P encS keyS H ∅`). The
program handed to them is that controller linked with the six-round program of the
adversary composed with the four-round controller. The reduction reads both tables once, when
it fetches the MLWE challenge and evaluates `readKeyView`; afterwards each coherent query of the
six-round program is one backend call. -/

section PassiveTables
open Compact.PassiveReduction

/-- Imported ports of the passive reduction: MLWE challenge, main table, packet hash. -/
abbrev RedIdx (P : Params) := Sender.KeyQ ⊕ (Port P.Addr ⊕ Port P.Packet)

/-- The indicator of the main or packet backend port of the passive reduction. -/
def redCost : Dom4 → RedIdx P → ℕ
  | .main, .inr (.inl _) => 1
  | .packet, .inr (.inr _) => 1
  | _, _ => 0

/-- The same indicator on the routed table ports. -/
def routedCost : Dom4 → (Port P.Addr ⊕ Port P.Packet) → ℕ
  | .main, .inl _ => 1
  | .packet, .inr _ => 1
  | _, _ => 0

/-- The same indicator on the ports of the plain random oracle, reads and queries alike. -/
def roCost : Dom4 → RO.Port P → ℕ
  | .main, .mainRead _ => 1
  | .main, .mainQuery => 1
  | .packet, .bindRead _ => 1
  | .packet, .bindQuery => 1
  | _, _ => 0

/-- The same indicator on the six-round routed interface: only coherent queries are charged. -/
def sixCost : Dom4 → Passive.PIdx P → ℕ
  | .main, .inr (.inr (.ro .mainQuery)) => 1
  | .packet, .inr (.inr (.ro .bindQuery)) => 1
  | _, _ => 0

theorem sixCost_main : sixCost (P := P) .main = mainCost P := by
  funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · cases q with
    | ro c => cases c <;> rfl
    | _ => rfl

theorem sixCost_packet : sixCost (P := P) .packet = BatchOTq.bindCost P := by
  funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · cases q with
    | ro c => cases c <;> rfl
    | _ => rfl

private theorem patchProtocol_cost (d : Dom4) (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) (p : RO.Port P) :
    IsCostBounded (portCost (WZ := Empty ⊕ RO.lend P p) (LE := Compact.RoutedLend P) (routedCost d))
      (((Compact.patchProtocol wm wb).handle p).run ()) (roCost d p) := by
  cases p with
  | mainRead a =>
    simp only [Compact.patchProtocol]
    cases wm a with
    | some => exact .pure _ _
    | none => cases d <;> exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  | bindRead p =>
    simp only [Compact.patchProtocol]
    cases wb p with
    | some => exact .pure _ _
    | none => cases d <;> exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  | mainQuery | bindQuery =>
    cases d <;> exact ((IsCostBounded.query _).bind fun _ => IsCostBounded.query _).bind (m := 0)
      fun _ => .pure _ 0

/-- A protocol read or query through the challenge-dependent writes reaches the backend of
its own domain at most once. -/
theorem patched_cost {V α : Type} (d : Dom4) (w : Writes P) {p : ProbOracleComp (ROPorts P V) α}
    {n : ℕ} (hp : IsCostBounded (portCost (roCost d)) p n) :
    IsCostBounded (portCost (WZ := V) (LE := Sum.elim (fun _ : Sender.KeyQ => Empty) (Compact.RoutedLend P))
      (redCost d)) (patched w p) n := by
  have h1 : IsCostBounded (portCost (WZ := V) (LE := Compact.RoutedLend P) (routedCost d))
      (ProbOracleComp.simulate (patchCall w) p) n := by
    rw [splitCost] at hp ⊢
    refine ProbOracleComp.isCostBounded_simulate (fun x => ?_) hp
    rw [← splitCost]
    rcases x with op | ⟨q, e⟩
    · exact IsCostBounded.query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).2
        (Cslib.Crypto.Protocols.UC.Quantum.isCostBounded_simulate_wireMap _
          (patchProtocol_cost d _ _ q))
  have h2 := (pot_liftImports (LL := fun _ : Sender.KeyQ => Empty) (L := Sender.KeySpec P)
    (c := redCost d) (cR := routedCost d) (fun g => by rcases g with _ | _ <;> cases d <;> rfl)
    (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0) h1 (fun _ => le_rfl))).toIsCostBounded
  exact h2.mono (by omega)

theorem readList_packetFree {V : Type} (l : List P.Addr) (T : P.Table) :
    IsCostBounded (portCost (WZ := V) (LE := RO.lend P) (roCost .packet)) (readList l T) 0 := by
  induction l generalizing T with
  | nil => exact .pure _ _
  | cons x xs ih =>
    simp only [readList, readMain]
    exact (IsCostBounded.query _).bind (m := 0) fun _ => ih _

private theorem readEval_packetFree {V β : Type} (T : P.Table) (u : Finset P.Addr)
    (v : P.Table → Finset P.Addr) (f : P.Table → β) :
    IsCostBounded (portCost (WZ := V) (LE := RO.lend P) (roCost .packet)) (readEval T u v f) 0 := by
  simp only [readEval, readSet]
  exact (readList_packetFree _ _).bind (m := 0) fun _ =>
    (readList_packetFree _ _).bind (m := 0) fun _ => .pure _ _

/-- The reduction's read program looks up the packet hash once, at the honest packet. -/
theorem readKeyView_packet {V : Type} (dflt : P.Table) (H : Receiver.Rows.RowHiding P)
    (n : FirstNonce P) (b : P.Row → ZMod 2) (sc : SendCoins P) (ρ : P.Seed) (ab : P.OutSeed)
    (tl : P.Row → ZMod 2 → H.Tail) :
    IsCostBounded (portCost (WZ := V) (LE := RO.lend P) (roCost .packet))
      (Compact.readKeyView dflt H n b sc ρ ab tl) 1 := by
  unfold Compact.readKeyView
  refine ((readEval_packetFree _ _ _ _).bind (m := 1 + 0) fun L => ?_).mono (by omega)
  refine (IsCostBounded.query _).bind (m := 0) fun h => ?_
  refine ((readEval_packetFree _ _ _ _).bind (m := 0) fun x => ?_).mono (by omega)
  obtain ⟨tg, Δ⟩ := x
  exact (readEval_packetFree _ _ _ _).bind (m := 0) fun O => .pure _ _

/-- The reduction's read program reads the main table at most `reads P` times. -/
theorem readKeyView_main {V : Type} (dflt : P.Table) (H : Receiver.Rows.RowHiding P) (c : Coins H) :
    IsCostBounded (portCost (WZ := V) (LE := RO.lend P) (roCost .main))
      (Compact.readKeyView dflt H c.n c.b c.sc c.ρ c.ab c.tl) (Compact.PassiveReduction.reads P) := by
  refine (readKeyView_bound dflt H c).of_le fun x => ?_
  rcases x with _ | _ | ⟨p, _⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases p <;> simp [portCost, roCost]

/-- The internal reads left to the reduction: all of them before its first activation. -/
def stateLeft {H : Receiver.Rows.RowHiding P} (R : ℕ) : Compact.PassiveReduction.State H → ℕ
  | .inl _ => R
  | .inr _ => 0

private theorem ready_cost {V : Type} [Nonempty P.Table] (d : Dom4) (H : Receiver.Rows.RowHiding P)
    (R : ℕ) (hR : ∀ c : Coins H, IsCostBounded (portCost (WZ := V) (LE := RO.lend P) (roCost d))
      (Compact.readKeyView dfltTable H c.n c.b c.sc c.ρ c.ab c.tl) R) (s : Compact.PassiveReduction.State H) :
    IsCostBounded (portCost (WZ := V) (LE := Sum.elim (fun _ : Sender.KeyQ => Empty) (Compact.RoutedLend P))
      (redCost d)) (ready H s) (stateLeft R s) := by
  cases s with
  | inr t => exact .pure _ _
  | inl c =>
    simp only [Compact.PassiveReduction.ready, stateLeft]
    refine ((IsCostBounded.query _).bind (m := R) fun ch => ?_).mono ?_
    · exact ((patched_cost (V := V) d _ (hR c)).bind (m := 0) fun v => .pure _ _).mono (by omega)
    · cases d <;> simp [portCost, redCost]

private theorem toPort_cost (d : Dom4) (c : CohQ) :
    roCost d (c.toPort P) = sixCost (P := P) d (Sum.inr (Sum.inr (NetQ.ro c))) := by
  cases c <;> cases d <;> rfl

theorem step_cost [Nonempty P.Table] (d : Dom4) (w : Writes P) (q : Passive.PIdx P) (s : Warm P) :
    IsCostBounded (portCost (WZ := Empty ⊕ RLend P q) (LE := Sum.elim (fun _ : Sender.KeyQ => Empty)
      (Compact.RoutedLend P)) (redCost d)) (step w q s) (sixCost d q) := by
  rcases q with ⟨i, x⟩ | a | nq
  · exact .pure _ _
  · exact .pure _ _
  · cases nq with
    | ro c =>
      simp only [Compact.PassiveReduction.step]
      refine ((patched_cost d w (IsCostBounded.query (cost := portCost (roCost d)) _)).bind (m := 0)
        fun _ => .pure _ _).mono ?_
      cases c <;> cases d <;> simp [portCost, roCost, sixCost]
    | deliver i =>
      simp only [Compact.PassiveReduction.step]
      apply (OracleComp.isCostBounded_map_iff _ _ _).2
      rw [splitCost]
      exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)
    | read i => exact .pure _ _
    | inject i m => exact .pure _ _

/-- **Main table and packet hash in the passive test.** If the six-round program makes at most
`q` coherent queries of domain `d` (main or packet), the passive reduction's calls to that
backend are at most `q + R`, where `R` bounds the domain's reads in `readKeyView`. -/
theorem passive_reduction_queries [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : Receiver.Rows.RowHiding P)
    (d : Dom4) (R : ℕ) (hR : ∀ (V : Type) (c : Coins H), IsCostBounded (portCost (WZ := V) (LE := RO.lend P) (roCost d))
      (Compact.readKeyView dfltTable H c.n c.b c.sc c.ρ c.ab c.tl) R)
    {X α : Type} (Y : ProbOracleComp (QPorts X (RLend P) (RSpec P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (sixCost d)) Y q) :
    IsCostBounded (portCost (redCost d)) (((controller encS keyS H).host X).link Y) (q + R) := by
  apply QMachine.isCostBounded_host_link_of_pot (controller encS keyS H) X (cI := redCost d)
    (fun s => stateLeft R s) R (fun s => by cases s <;> simp [stateLeft]) _ hY
  intro q s
  have h : IsCostBoundedPot (portCost (WZ := Empty ⊕ RLend P q) (LE := Sum.elim (fun _ : Sender.KeyQ => Empty)
      (Compact.RoutedLend P)) (redCost d)) (fun x => stateLeft R x.2) (((controller encS keyS H).handle q).run s)
      ((0 + stateLeft R s) + (0 + sixCost d q)) := by
    refine (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0)
      (ready_cost d H R (hR _) s) (fun _ => le_rfl)).bind (m := 0 + sixCost d q) fun x => ?_
    obtain ⟨w, t⟩ := x
    refine IsCostBoundedPot.bind (Φ := fun x : RSpec P q × Compact.PassiveReduction.State H => stateLeft R x.2) (m := 0)
      (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0) (step_cost d w q t) (fun _ => le_rfl)) fun y => ?_
    obtain ⟨r, t'⟩ := y
    exact .pure _ _ (Nat.zero_le _)
  exact h.mono (by omega)

/-- `Q̂_m ≤ Q_m + reads P` in the passive test, at the passive reduction's backends. -/
theorem passive_main_queries [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : Receiver.Rows.RowHiding P)
    {X α : Type} (Y : ProbOracleComp (QPorts X (RLend P) (RSpec P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (mainCost P)) Y q) :
    IsCostBounded (portCost (redCost .main)) (((controller encS keyS H).host X).link Y)
      (q + Compact.PassiveReduction.reads P) :=
  passive_reduction_queries encS keyS H .main _ (fun _ c => readKeyView_main dfltTable H c) Y
    (by rw [sixCost_main]; exact hY)

/-- `Q̂_b ≤ Q_b + 1` in the passive test, at the passive reduction's backends. -/
theorem passive_packet_queries [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : Receiver.Rows.RowHiding P)
    {X α : Type} (Y : ProbOracleComp (QPorts X (RLend P) (RSpec P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (BatchOTq.bindCost P)) Y q) :
    IsCostBounded (portCost (redCost .packet)) (((controller encS keyS H).host X).link Y) (q + 1) :=
  passive_reduction_queries encS keyS H .packet _ (fun _ c => readKeyView_packet dfltTable H _ _ _ _ _ _) Y
    (by rw [sixCost_packet]; exact hY)

end PassiveTables

/-! ### The passive test: from four rounds to six

The six-round program handed to the passive reduction is the adversary composed with
`PassiveReads.withCompressed` (the four-round controller over the first-message and challenge
backends), linked with the environment. Its coherent main and packet queries are exactly the
four-round program's: the controller turns each `.main` or `.bind` activation into one six-round
coherent query and otherwise only delivers, reads and calls its own hash backends. -/

section PassiveSix
open PassiveReads
open ReceiverExchange (innerPrice outerPrice lowerPrice)

/-- The main or packet price on the passive controller's imports: only the six-round interface
is charged. -/
def olTable (main : Bool) : OLIdx P → ℕ
  | .inl q => innerPrice main q
  | .inr _ => 0

private abbrev tcost (P : Params) (V : Type) (main : Bool) :=
  portCost (WZ := V) (LE := Sum.elim (ReceiverExchange.InnerL P) (OL P)) (olTable (P := P) main)

private theorem wire_price {V : Type} (main : Bool) (q : NetQ P) (e : LN P q ↪ V) :
    IsCostBounded (portCost (innerPrice main)) (ReceiverExchange.wireCall q e) (innerPrice main (.inr q)) :=
  (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem inner_price {V α : Type} (main : Bool) {p : ProbOracleComp (ReceiverExchange.Ports P V) α}
    {n : ℕ} (h : IsCostBounded (portCost (innerPrice main)) p n) :
    IsCostBounded (tcost P V main) (inner p) n := by
  rw [tcost, splitCost]
  rw [splitCost] at h
  refine ProbOracleComp.isCostBounded_simulate (fun x => ?_) h
  rw [← splitCost]
  rcases x with op | ⟨i, w⟩
  · exact IsCostBounded.query _
  · exact IsCostBounded.query _

private theorem fetch_price {V : Type} (main : Bool) :
    IsCostBounded (portCost (innerPrice main))
      (PassiveExchange.fetch (P := P) (PassiveExchange.deliverCall (V := V))) 0 := by
  unfold PassiveExchange.fetch
  repeat' first
    | exact IsCostBounded.pure _ _
    | refine (wire_price main (.deliver _) _).bind (m := 0) fun a => ?_
    | split

private theorem delivery_price {V : Type} (main : Bool) (i : Fin 2) (s : Small P) :
    IsCostBounded (portCost (innerPrice main))
      (PassiveExchange.deliveryWith (PassiveExchange.deliverCall (V := V)) i s) 0 := by
  simp only [PassiveExchange.deliveryWith]
  split <;> first | exact .pure _ _ | (split <;> exact .pure _ _) |
    exact (wire_price main (.deliver i) _).bind (m := 0) fun _ => .pure _ _

private theorem net_table (main : Bool) (q : Query P) (s : Small P) :
    IsCostBounded (tcost P (Empty ⊕ lend P q) main) (PassiveReads.net q s)
      (outerPrice main (.inr (.inr q))) := by
  cases q with
  | deliver i => exact inner_price main (delivery_price main i s)
  | read i => exact .pure _ _
  | inject i m => exact .pure _ _
  | main => exact inner_price main ((wire_price main (.ro .mainQuery) _).bind (m := 0) fun _ => .pure _ _)
  | bind => exact inner_price main ((wire_price main (.ro .bindQuery) _).bind (m := 0) fun _ => .pure _ _)
  | first => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
  | challenge => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem prepare_table {V : Type} (main : Bool) (c : PassiveReads.Cache P) :
    IsCostBounded (tcost P V main) (prepare c) 0 := by
  cases c with
  | some s => exact .pure _ _
  | none =>
    refine (inner_price main (fetch_price main)).bind (m := 0) fun p => ?_
    cases p with
    | none => exact .pure _ _
    | some p => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem cached_table (main : Bool) (q : Query P) (c : PassiveReads.Cache P) :
    IsCostBounded (tcost P (Empty ⊕ lend P q) main) (cached q c) (outerPrice main (.inr (.inr q))) := by
  have h : IsCostBounded (tcost P (Empty ⊕ lend P q) main) (cached q c)
      (0 + (outerPrice main (.inr (.inr q)) + 0)) := by
    unfold cached
    exact (prepare_table main c).bind (m := outerPrice main (.inr (.inr q)) + 0) fun s =>
      (net_table main q s).bind (m := 0) fun x => by
        obtain ⟨r, t⟩ := x
        exact .pure _ _
  exact h.mono (by omega)

/-- The four-round passive controller passes main and packet queries one for one. -/
theorem passive_controller_tables (main : Bool) {W α : Type}
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (ReceiverExchange.RSpec4 P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (outerPrice main)) Y q) :
    IsCostBounded (portCost (liftC (olTable main)))
      ((((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Y)
      q := by
  rw [← Nat.add_zero q]
  apply QMachine.isCostBounded_host_link_of_pot
    ((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) W
    (cI := liftC (olTable main)) (fun _ => 0) 0 (fun _ => le_rfl) _ hY
  intro p s
  rcases p with ⟨i,x⟩ | a | q
  · erw [QMachine.liftRight_handle_inl]
    apply IsCostBoundedPot.map
    refine IsCostBoundedPot.mono (n := 0 + 0)
      (IsCostBoundedPot.of_isCostBounded (m := 0) ?_ (fun _ => le_rfl)) ?_
    · exact IsCostBounded.query _
    · show 0 + 0 ≤ 0 + 0
      omega
  · exact .pure _ _ (Nat.zero_le _)
  · erw [QMachine.liftRight_handle_inr]
    refine pot_liftImports (fun _ => rfl) ?_
    exact (IsCostBoundedPot.of_isCostBounded (m := 0) (cached_table main q s) (fun _ => le_rfl)).mono
      (by show 0 + outerPrice main (.inr (.inr q)) ≤ outerPrice main (.inr (.inr q)) + 0; omega)

theorem lowerPrice_main : lowerPrice (P := P) true = mainCost P := by
  funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · cases q with
    | ro c => cases c <;> rfl
    | _ => rfl

theorem lowerPrice_packet : lowerPrice (P := P) false = BatchOTq.bindCost P := by
  funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · cases q with
    | ro c => cases c <;> rfl
    | _ => rfl

variable [Nonempty P.Seed]

/-- The hash backends below the passive controller are closed: they pass the six-round
interface one for one and make no call of their own. -/
theorem passive_backend_tables (main : Bool) {W α : Type}
    {X : ProbOracleComp (QPorts W _ _) α} {q : ℕ}
    (hX : IsCostBounded (portCost (liftC (olTable main))) X q) :
    IsCostBounded (portCost (lowerPrice main))
      ((((PassiveReads.backend (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link X)
      q := by
  rw [← Nat.add_zero q]
  apply QMachine.isCostBounded_host_link_of_pot
    ((PassiveReads.backend (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) W
    (cI := lowerPrice main) (fun _ => 0) 0 (fun _ => le_rfl) _ hX
  intro p s
  rcases p with ⟨i,x⟩ | r | r
  · erw [QMachine.liftRight_handle_inl]
    apply IsCostBoundedPot.map
    refine IsCostBoundedPot.mono (n := 0 + 0)
      (IsCostBoundedPot.of_isCostBounded (m := 0) ?_ (fun _ => le_rfl)) ?_
    · exact IsCostBounded.query _
    · show 0 + 0 ≤ 0 + 0
      omega
  · erw [QMachine.liftRight_handle_inr]
    refine pot_liftImports (cR := innerPrice main) (fun _ => rfl) ?_
    have h : IsCostBounded (portCost (innerPrice main))
        (((PassiveReads.backend (P := P)).handle (.inl r)).run s) (innerPrice main r + 0) :=
      (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
    exact (IsCostBoundedPot.of_isCostBounded (m := 0) h (fun _ => le_rfl)).mono
      (by show 0 + (innerPrice main r + 0) ≤ innerPrice main r + 0; omega)
  · erw [QMachine.liftRight_handle_inr]
    refine pot_liftImports (cR := innerPrice main) (fun _ => rfl) ?_
    have h0 := IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl)
      (((PassiveReads.compressed P).handle r).run s)
    have h : IsCostBounded (portCost (innerPrice main))
        (((PassiveReads.backend (P := P)).handle (.inr r)).run s) 0 := by
      rw [splitCost]
      refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0) (fun x => ?_)
        (h0.of_le fun x => by rcases x with _ | _ <;> exact le_rfl)
      rcases x with op | ⟨i, _⟩
      · exact IsCostBounded.query _
      · exact i.elim
    exact (IsCostBoundedPot.of_isCostBounded (m := 0) h (fun _ => le_rfl)).mono
      (by show 0 + 0 ≤ 0 + 0; omega)

/-- The four-round passive controller over its hash backends passes main and packet queries
one for one to the six-round interface. -/
theorem withCompressed_tables (main : Bool) {W α : Type}
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (ReceiverExchange.RSpec4 P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost (outerPrice main)) Y q) :
    IsCostBounded (portCost (lowerPrice main))
      ((((PassiveReads.withCompressed (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Y)
      q := by
  erw [QMachine.liftRight_comp (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    (PassiveReads.controller P) (PassiveReads.backend (P := P)),
    QMachine.host_comp_link, Machine.link_comp]
  exact Cslib.Crypto.Protocols.UC.Quantum.isCostBounded_simulate_wireMap _
    (passive_backend_tables main (passive_controller_tables main Y hY))

/-- **Six-round counts in the passive test.** The six-round program handed to the passive
reduction makes as many coherent main (packet) queries as the four-round execution. -/
theorem passive_six_queries {Q R : Type} {L : ℕ → Q → Type} [Nonempty P.Table] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    [Nonempty P.RowPub]
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (main : Bool) {q : ℕ}
    (h : IsCostBounded (portCost (outerPrice main)) (linked A Z κ z ∅) q) :
    IsCostBounded (portCost (lowerPrice main))
      (((((PassiveReads.interactive A) κ ∅).liftRight (LP P)
        (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z)) q := by
  change IsCostBounded _ (((((A κ ∅).comp PassiveReads.withCompressed).liftRight _ _).host _).link (Z κ z)) q
  erw [QMachine.liftRight_comp (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) (A κ ∅)
    PassiveReads.withCompressed, QMachine.host_comp_link, Machine.link_comp]
  exact Cslib.Crypto.Protocols.UC.Quantum.isCostBounded_simulate_wireMap _
    (withCompressed_tables main _ h)

/-- The internal calls of the passive test, per domain: the reduction's reads of the main table
(`reads P`, all before its first activation), its one packet lookup, and the passive
controller's one first-message lookup. The prescribed challenge answer needs no call. -/
def passiveHat (P : Params) (Qd : Dom4 → ℕ) : Dom4 → ℕ
  | .main => Qd .main + Compact.PassiveReduction.reads P
  | .packet => Qd .packet + 1
  | .first => Qd .first + 1
  | .challenge => Qd .challenge

/-- **Internal calls in the passive test, all four domains.** Under a per-domain budget of the
four-round execution, the main and packet backends (below the passive reduction) and the
first-message and challenge backends (below the four-round controller) receive at most
`passiveHat P Qd d` calls of their domain. -/
theorem passive_domain_queries {Q R : Type} {L : ℕ → Q → Type} [Nonempty P.Table] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    [Nonempty P.RowPub] (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ)
    (z : List Bool) {Qd : Dom4 → ℕ} (hQ : DomainBudget A Z κ z ∅ Qd) :
    IsCostBounded (portCost (redCost .main))
      (((Compact.PassiveReduction.controller encS keyS H).host _).link
        (((((PassiveReads.interactive A) κ ∅).liftRight (LP P)
          (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z)))
      (passiveHat P Qd .main) ∧
    IsCostBounded (portCost (redCost .packet))
      (((Compact.PassiveReduction.controller encS keyS H).host _).link
        (((((PassiveReads.interactive A) κ ∅).liftRight (LP P)
          (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z)))
      (passiveHat P Qd .packet) ∧
    IsCostBounded (portCost (liftC (olCost .first)))
      ((((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host _).link
        (linked A Z κ z ∅)) (passiveHat P Qd .first) ∧
    IsCostBounded (portCost (liftC (olCost .challenge)))
      ((((PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host _).link
        (linked A Z κ z ∅)) (passiveHat P Qd .challenge) := by
  have hm := hQ.bound .main
  have hb := hQ.bound .packet
  rw [domCost_main] at hm
  rw [domCost_packet] at hb
  refine ⟨passive_main_queries encS keyS H _ ?_, passive_packet_queries encS keyS H _ ?_,
    passive_first_queries _ (hQ.bound .first), passive_challenge_queries _ (hQ.bound .challenge)⟩
  · rw [← lowerPrice_main]
    exact passive_six_queries A Z κ z true hm
  · rw [← lowerPrice_packet]
    exact passive_six_queries A Z κ z false hb

end PassiveSix

end QromOT.BatchOT.FS.Domains
