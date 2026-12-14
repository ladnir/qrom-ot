import QromOT.Efficiency.Simulator.Link.Budget

/-! # Pathwise setup costs of the full linked ideal execution -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLinked

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside Caller Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthenticatedReceiver
open AuthReceiverReplayCaller CertifiedSimComposition CertifiedSimBudget
open OracleComp (IsCostBounded IsCostBoundedPot)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}

private theorem port_sim {J J' V α : Type} {L R : J → Type} {L' R' : J' → Type}
    {c : J → ℕ} {d : J' → ℕ}
    {F : (q : QOp V ⊕ (Σ i, L i ↪ V)) →
      ProbOracleComp (QPorts V L' R') (QPorts V L R q)}
    {Y : ProbOracleComp (QPorts V L R) α} {b : ℕ}
    (h : IsCostBounded (portCost c) Y b)
    (hf : ∀ q, IsCostBounded (portCost d) (F q) (portCost (WZ := V) (LE := L) c (.inr q))) :
    IsCostBounded (portCost d) (ProbOracleComp.simulate F Y) b := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine h.interpret fun q => ?_
  cases q with
  | inl k =>
    change IsCostBounded _ (ProbOracleComp.sample (ProbComp.unifFin k)) 0
    rw [ProbOracleComp.sample_eq_liftLeft, ProbComp.unifFin, OracleComp.liftLeft_query]
    exact IsCostBounded.query (cost := portCost d) (.inl k)
  | inr q => exact hf q

private abbrev IdealNet (P : Params) := RoutedNetQ 2 (BatchInput P) (AuthenticatedForward.Back P)
private abbrev Frontier (P : Params) := (Fin 2 × BatchInput P) ⊕ IdealNet P

def frontPrice {X : Type} (c : Charge) :
    Frontier P ⊕ (X × Quantum.ProgrammableRO.Request (Value (P := P))) → ℕ :=
  price (Sum.elim (fun _ => 0) (localPrice c)) (globalPrice c)

def envPrice {X : Type} (c : Charge) (a : AQ → ℕ) :
    ((Fin 2 × BatchInput P) ⊕ AQ) ⊕ (X × Quantum.ProgrammableRO.Request (Value (P := P))) → ℕ :=
  price (Sum.elim (fun _ => 0) a) (globalPrice c)

omit [DecidableEq Sid] in
/-- Link the ideal adversary into the caller without losing the price of
backdoor calls to the wrapped functionality. -/
theorem joint_ideal_cost (sid : Sid) (C : Finset (Fin 2)) (A : IdealAdv P sid AQ AR LA)
    (Z : ScopedCaller P sid C AQ AR LA) (k : ℕ) (z : List Bool) (c : Charge) (a : AQ → ℕ) {b : ℕ}
    (hA : ∀ q st, IsCostBounded (portCost (price (localPrice (P := P) c) (globalPrice c)))
      (((A.machine k C).handle q).run st) (a q))
    (hZ : IsCostBounded (portCost (envPrice (P := P) c a)) (Z k z) b) :
    IsCostBounded (portCost (frontPrice (P := P) c)) (joint A C Z k z) b := by
  let M := outer A C k
  have hz : IsCostBounded (portCost (envPrice (P := P) c a))
      (Quantum.GlobalPort.bindEnv (LG := SetupL P Sid) (B := SetupR P)
        (outside (held sid 2) Position.party C) Z k z) b := by
    apply port_sim hZ
    rintro (op | ⟨(j | i) | r, e⟩) <;> exact IsCostBounded.query _
  apply QMachine.isCostBounded_host_link_of_pot M (Z.Reg k) (fun _ => 0) 0
    (fun _ => le_rfl) _ hz
  intro q s
  simp only [Nat.add_zero]
  suffices h : IsCostBounded (portCost (frontPrice (P := P) c)) ((M.handle q).run s) (envPrice c a q) by
    simpa only [Nat.zero_add] using (IsCostBoundedPot.of_isCostBounded (m := 0)
      (Φ := fun _ => 0) h (fun _ => le_rfl))
  rcases q with (p | i) | g
  · unfold M outer
    rw [QMachine.gLiftAdversary_handle_party]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  · unfold M outer
    rw [QMachine.gLiftAdversary_handle_adv]
    have ha : IsCostBounded (portCost (price (localPrice (P := P) c) (globalPrice c)))
        ((((Quantum.GlobalPort.routeAccess A) k C).handle i).run s) (a i) := by
      apply port_sim (hA i s)
      rintro (op | ⟨j | r, e⟩) <;> exact IsCostBounded.query _
    apply port_sim ha
    rintro (op | ⟨j | r, e⟩) <;> exact IsCostBounded.query _
  · unfold M outer
    rw [QMachine.gLiftAdversary_handle_setup]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

private abbrev idealFront (sid : Sid) (C : Finset (Fin 2)) (k : ℕ) :=
  front (AuthenticatedForward.protocol (P := P) sid) C k

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem front_ideal_cost (sid : Sid) (C : Finset (Fin 2)) (k : ℕ) (c : Charge)
    (q : Frontier P ⊕ (Caller (Position Sid 2) × Quantum.ProgrammableRO.Request (Value (P := P))))
    (st : (idealFront sid C k).State) :
    IsCostBounded (portCost (globalPrice (P := P) c)) (((idealFront sid C k).handle q).run st)
      (frontPrice c q) := by
  rcases q with (⟨i,x⟩ | ⟨i,x⟩ | b | w) | g
  · by_cases hi : i ∈ C
    · erw [show (((idealFront sid C k).handle (.inl (.inl (i,x)))).run st) = pure (none,st) by
          unfold idealFront front
          erw [QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inl_of_mem _ _ hi]
          rfl]
      exact .pure _ _
    · unfold idealFront front
      erw [QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inl_of_notMem _ _ hi]
      exact .pure _ _
  · by_cases hi : i ∈ C
    · unfold idealFront front
      erw [QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi]
      exact .pure _ _
    · unfold idealFront front
      erw [QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      exact .pure _ _
  · unfold idealFront front
    erw [QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inr]
    cases b <;> exact .pure _ _
  · unfold idealFront front
    erw [QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inr]
    change IsCostBounded _ (Prod.map Sum.inr id <$>
      (((AuthenticatedForward.boundProtocol (P := P) sid k C).handle (.inr (.inr w))).run st)) _
    rw [Quantum.ProgrammableRO.wrap_program _ _ sid (AuthenticatedForward.ideal P) k C w st,
      Functor.map_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  · unfold idealFront front
    rw [QMachine.shareRight_handle_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] in
/-- The ideal wrapper submits each private batch once to the native setup.
All other classical OT commands are free in these setup accounts. -/
theorem setup_program_cost (sid : Sid) (C : Finset (Fin 2))
    (A : IdealAdv P sid AQ AR LA) (Z : ScopedCaller P sid C AQ AR LA) (k : ℕ) (z : List Bool)
    (c : Charge) (a : AQ → ℕ) {b : ℕ}
    (hA : ∀ q st, IsCostBounded (portCost (price (localPrice (P := P) c) (globalPrice c)))
      (((A.machine k C).handle q).run st) (a q))
    (hZ : IsCostBounded (portCost (envPrice (P := P) c a)) (Z k z) b) :
    IsCostBounded (portCost (globalPrice (P := P) c))
      (setupProgram (AuthenticatedForward.protocol (P := P) sid) A C Z k z) b := by
  change IsCostBounded _ (((idealFront sid C k).host _).link (joint A C Z k z)) b
  exact (QMachine.isCostBounded_host_link_of_pot (idealFront sid C k) ((joint A C Z).Reg k)
    (fun _ => 0) 0 (fun _ => le_rfl) (fun q s => by
      simpa only [Nat.zero_add, Nat.add_zero] using
        (IsCostBoundedPot.of_isCostBounded (m := 0) (front_ideal_cost sid C k c q s) (fun _ => le_rfl)))
    (joint_ideal_cost sid C A Z k z c a hA hZ)).mono (by omega)
/-- The complete program seen by the native setup obeys the environment's
pathwise budget after accounting for each adversary activation's private
schedule and direct requests. -/
theorem simulator_setup_program_cost (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
    (k : ℕ) (z : List Bool) (c : Charge) (schedule direct : AQ → ℕ) {b : ℕ}
    (hSchedule : ∀ q st, IsCostBounded
      (portCost (price (schedulePrice (P := P)) (fun _ => 0)))
      (((A.machine k C).handle q).run st) (schedule q))
    (hDirect : ∀ q st, IsCostBounded
      (portCost (price (fun _ => 0) (globalPrice c)))
      (((A.machine k C).handle q).run st) (direct q))
    (hZ : IsCostBounded
      (portCost (envPrice (P := P) c (fun q => schedule q * branchBudget P C c + direct q)))
      (Z k z) b) :
    IsCostBounded (portCost (globalPrice (P := P) c))
      (setupProgram (AuthenticatedForward.protocol (P := P) sid)
        (AuthenticatedOT.simulator sid encS keyS cfg H A) C Z k z) b :=
  setup_program_cost sid C _ Z k z c _
    (fun q st => simulator_cost_of_budgets sid encS keyS cfg H A k C c q (hSchedule q) (hDirect q) st) hZ
end QromOT.BatchOT.Global.CertifiedSimLinked
