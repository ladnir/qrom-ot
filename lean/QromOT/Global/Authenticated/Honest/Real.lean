import QromOT.Global.Authenticated.Receiver
import QromOT.Global.Authenticated.Tables
import QromOT.Global.Security.RealStock

/-! # Native authenticated real OT schedule on the effective target table -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthenticatedReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverReal ReceiverRealReads AuthenticatedLayout
open AuthenticatedForward (SetupState)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]


private abbrev HashPorts (P : Params) (Sid : Type) [Session Sid] (k : ℕ) :=
  QPorts (Reg P Sid ⊕ Empty) (Stamped (Position Sid 2) (AuthenticatedLayout.SetupL P Sid k))
    (Stamped (Position Sid 2) (AuthenticatedLayout.SetupR P))

private def tagImport (sid : Sid) (k : ℕ) (i : Fin 2) :
    (q : QOp (Reg P Sid ⊕ Empty) ⊕ (Σ g : Programmable.Public,
      ReceiverReal.SetupL P Sid k g ↪ Reg P Sid ⊕ Empty)) →
    ProbOracleComp (HashPorts P Sid k)
      (QPorts (Reg P Sid ⊕ Empty) (ReceiverReal.SetupL P Sid k) Programmable.PublicSpec q)
  | .inl op => ProbOracleComp.query (spec := HashPorts P Sid k) (.inl op)
  | .inr ⟨.eval,e⟩ => ProbOracleComp.query (spec := HashPorts P Sid k)
      (.inr ⟨(.component ⟨sid,some i⟩, .eval),e⟩)

private def endpointParty : Schedule P → Fin 2
  | .deliver i | .read i => i
  | .inject i _ => i + 1

private def mount : Reg P Sid ⊕ Empty ↪ (Empty ⊕ Reg P Sid) ⊕ Empty :=
  innerWires (Function.Embedding.refl _) (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)

private abbrev below {W : Type} (κ : ℕ) (e : Empty ↪ W) :=
  (nativeSetup P Sid κ).below (Empty ⊕ Reg P Sid) (resolve e)

private def shiftedAction (W : Type) (sid : Sid) (g : SetupState P Sid)
    (j : ReceiverPhysicalTrigger.Action P) :=
  ProbOracleComp.simulate (wireMap (stockWires (W := W)).toEmbedding) (closedAction sid (unpack g.lookup) j)

private def localAction (sid : Sid) (k : ℕ) (i : Fin 2) (j : ReceiverPhysicalTrigger.Action P) :=
  ProbOracleComp.simulate (wireMap mount) (ProbOracleComp.simulate (tagImport sid k i) (interpret (Lend := Empty) sid j))

set_option maxHeartbeats 1000000 in
private theorem mount_action {W : Type} (sid : Sid) (κ : ℕ) (i : Fin 2) (e : Empty ↪ W)
    (g : SetupState P Sid) (j : ReceiverPhysicalTrigger.Action P) :
    (below κ e).runFrom (localAction sid κ i j) g =
      (fun a => (a,g)) <$> shiftedAction W sid g j := by
  rcases j with ⟨h,x⟩ | req
  · unfold localAction shiftedAction closedAction
    rw [← answer_lookup g]
    rfl
  · unfold localAction shiftedAction closedAction
    rw [← answer_lookup g]
    rfl

set_option maxHeartbeats 1000000 in
private theorem mount_code {W α : Type} (sid : Sid) (κ : ℕ) (i : Fin 2) (e : Empty ↪ W)
    (g : SetupState P Sid) (Y : ReceiverHonestProgram.Code P α) :
    (below κ e).runFrom (ProbOracleComp.simulate (localAction sid κ i) Y) g =
      (fun a => (a,g)) <$> ProbOracleComp.simulate (shiftedAction W sid g) Y := by
  induction Y using ProbOracleComp.induction generalizing g with
  | pure v => rfl
  | sample_bind n next ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
    apply bind_congr
    intro a
    exact ih a g
  | query_bind j next ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_bind, mount_action, bind_map_left, map_bind]
    apply bind_congr
    intro a
    exact ih a g

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :=
  Quantum.GlobalPort.bindTarget (AuthenticatedReal.protocol sid encS keyS)

abbrev stock (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ)
    (C : Finset (Fin 2)) :=
  qgExecMachine (nativeSetup P Sid) (bound sid encS keyS)
    (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)) k C

abbrev LocalState (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) := (bound sid encS keyS k C).State

omit [DecidableEq Sid] in
private theorem state_full (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1}) :
    LocalState sid encS keyS k C = OTReal.Local P := by
  simp only [LocalState, bound, Quantum.GlobalPort.bindTarget, Quantum.GlobalPort.bindPort,
    Quantum.GlobalPort.simulatePorts, AuthenticatedReal.protocol,
    OTReal.protocol, ite_eq_right h]

private abbrev toFull (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1})
    (x : LocalState sid encS keyS k C) := cast (state_full sid encS keyS k C h) x

private def scheduled (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P)
    (st : LocalState sid encS keyS k C) :
    ReceiverHonestProgram.Code P (Option (FS.Message P) × LocalState sid encS keyS k C) :=
  if h : C = {1} then by
    subst C
    exact ReceiverReal.schedule (Classical.choice ‹Nonempty P.Table›) q st
  else
    Prod.map id (cast (state_full sid encS keyS k C h).symm) <$>
      OTReal.network C (Classical.choice ‹Nonempty P.Table›) q (toFull sid encS keyS k C h st)

omit [DecidableEq Sid] in
private theorem bound_schedule (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P)
    (st : LocalState sid encS keyS k C) :
    (((bound sid encS keyS k C).handle (.inr q)).run st) =
      ProbOracleComp.simulate (fun a => ProbOracleComp.simulate (tagImport sid k (endpointParty q))
        (interpret (Lend := Empty) sid a)) (scheduled sid encS keyS k C q st) := by
  have allCases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  rcases allCases C with rfl | rfl | rfl | rfl <;>
    change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ (ProbOracleComp.simulate _ _)) =
      ProbOracleComp.simulate _ _
  all_goals
    simp only [ProbOracleComp.simulate_simulate]
    congr 1
    funext a
    cases q <;> rcases a with ⟨j,x⟩ | req <;> rfl
  all_goals change _ = id <$> _; exact (id_map _).symm


/-- The actual schedule kernel on the target tables, with the original real
protocol state. Native public reads are interpreted on the effective table. -/
def scheduleKernel (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2))
    (t : FixedTables.Tables P) (q : Schedule P) (st : LocalState sid encS keyS k C) :
    PMF (Option (FS.Message P) × LocalState sid encS keyS k C) :=
  (ProbOracleComp.runWith (realAlgebraic sid (fun _ => t))
    (scheduled sid encS keyS k C q st) ()).map Prod.fst

set_option maxHeartbeats 1600000 in
private theorem stock_host_schedule {W : Type} (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2))
    (q : Schedule P) (e : Empty ↪ W) (st : LocalState sid encS keyS k C) (g : SetupState P Sid) :
    ((((stock sid encS keyS k C).host W).handle (.inr ⟨.inl (.inr (.inr q)),e⟩)).run (((),st),g)) =
      (fun (x,s) => (Sum.inr x,(((),s),g))) <$>
        ProbOracleComp.simulate (wireMap stockWires.toEmbedding)
          (ProbOracleComp.simulate (closedAction sid (unpack g.lookup))
            (scheduled sid encS keyS k C q st)) := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  simp only [AuthenticatedReceiver.relay, AuthenticatedAbsorb.dummy,
    Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
    Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts, StateT.run, StateT.lift,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_map, bind_pure_comp]
  repeat' erw [Machine.runFrom_map]
  erw [Machine.runFrom_query, QMachine.below_handle_inr,
    QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inr]
  erw [StateT.run_map, ProbOracleComp.simulate_map, Machine.runFrom_map]
  have mm {A B D : Type} (f : A → B) (g : B → D)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  erw [bound_schedule]
  erw [ProbOracleComp.simulate_simulate]
  have hm :
      innerWires (Function.Embedding.refl ((Empty ⊕ Reg P Sid) ⊕ Empty))
        (Function.Embedding.inr : Empty ↪ Empty ⊕ Empty) = mount := by
    ext x
    rcases x with x | x
    · rfl
    · exact x.elim
  erw [hm]
  change _ <$> (below k e).runFrom
    (ProbOracleComp.simulate (localAction sid k (endpointParty q))
      (scheduled sid encS keyS k C q st)) g = _
  erw [mount_code, ProbOracleComp.simulate_simulate]
  repeat' erw [mm]
  rfl

/-- Every scheduled activation is a local classical transition on the target
table. Native basis reads restore the private scratch and keep all live setup
state, even after arbitrary foreign writes. -/
theorem closedSchedule {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ)
    (C : Finset (Fin 2)) (q : Schedule P) (e : Empty ↪ W) (st : LocalState sid encS keyS k C)
    (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS k C).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((((),st),g),zeroExtend ρ (Wires.card (StockReg P Sid))) =
      (scheduleKernel sid encS keyS k C (unpack g.lookup sid) q st).map
        (fun (x,t) => (Sum.inr x, (((),t),g), zeroExtend ρ (Wires.card (StockReg P Sid)))) := by
  unfold QMachine.closedCall
  erw [stock_host_schedule, ProbOracleComp.runWith_map, run_closedProgram_stockWires]
  simp only [scheduleKernel, PMF.map_comp]
  rfl


private theorem allCases (C : Finset (Fin 2)) :
    C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

/-- The real endpoint's typed input and poll transition. -/
def partyKernel (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (st : LocalState sid encS keyS k C) : Option (OTOutput P.Output) × LocalState sid encS keyS k C :=
  if h : C = {1} then by
    subst C
    exact if i ∈ ({1} : Finset (Fin 2)) then (none,st) else ReceiverRealReads.party i x st
  else
    Prod.map id (cast (state_full sid encS keyS k C h).symm)
      (OTReal.inputs C i x (toFull sid encS keyS k C h st))

set_option maxHeartbeats 1600000 in
/-- Direct honest inputs and polls use the same typed transition without making
an oracle call or changing the device state. -/
theorem handle_party (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (st : LocalState sid encS keyS k C) (g : SetupState P Sid) :
    (((stock sid encS keyS k C).handle (.inl (.inl (i,x)))).run (((),st),g)) =
      let r := partyKernel sid encS keyS k C i x st
      pure (r.1, (((),r.2),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl

set_option maxHeartbeats 1600000 in
/-- Routed party inputs sent through the network interface are ignored by
the real endpoint. -/
theorem handle_routed_input (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (st : LocalState sid encS keyS k C) (g : SetupState P Sid) :
    (((stock sid encS keyS k C).handle (.inl (.inr (.inl (i,x))))).run (((),st),g)) =
      pure (.inl none, (((),st),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> cases x <;> rfl

/-- Embed the audited FS state into the native protocol's local state at each
corruption set. The corrupt receiver's unused private data are omitted. -/
def represent (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (st : FS.State P) : LocalState sid encS keyS k C :=
  if h : C = {1} then by
    subst C
    exact ReceiverRealReads.Memory.ofFS st
  else cast (state_full sid encS keyS k C h).symm (OTReal.Local.ofFS st)

omit [DecidableEq Sid] in
theorem partyKernel_represent (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (s : FS.State P) :
    partyKernel sid encS keyS k C i x (represent sid encS keyS k C s) =
      Prod.map id (represent sid encS keyS k C) (FS.party C i x s) := by
  rcases allCases C with rfl | rfl | rfl | rfl
  · have h : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    simp only [partyKernel, represent, dite_eq_right h, toFull]
    change Prod.map id id (OTReal.inputs ∅ i x (OTReal.Local.ofFS s)) =
        Prod.map id OTReal.Local.ofFS (FS.party _ i x s)
    rw [OTReal.inputs_eq]
    rfl
  · have h : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    simp only [partyKernel, represent, dite_eq_right h, toFull]
    change Prod.map id id (OTReal.inputs {0} i x (OTReal.Local.ofFS s)) =
        Prod.map id OTReal.Local.ofFS (FS.party _ i x s)
    rw [OTReal.inputs_eq]
    rfl
  · fin_cases i
    · exact ReceiverRealReads.party_eq _ _ _
    · rfl
  · have h : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
    simp only [partyKernel, represent, dite_eq_right h, toFull]
    change Prod.map id id (OTReal.inputs Finset.univ i x (OTReal.Local.ofFS s)) =
        Prod.map id OTReal.Local.ofFS (FS.party _ i x s)
    rw [OTReal.inputs_eq]
    rfl


omit [DecidableEq Sid] in
theorem scheduleKernel_represent (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (s : FS.State P) :
    scheduleKernel sid encS keyS k C (FixedTables.ofState s) q (represent sid encS keyS k C s) =
      PMF.pure (Prod.map id (represent sid encS keyS k C) (OTReal.localStep C q s)) := by
  classical
  let t := fun _ : Sid => FixedTables.ofState s
  have hh : s.H = ⟨(t sid).first,(t sid).challenge⟩ := rfl
  have hf (C : Finset (Fin 2)) :=
    OTReal.run_network_algebraic sid t C q s ⟨rfl,rfl,hh⟩
  have hr := ReceiverReal.run_schedule_algebraic sid t q s rfl rfl hh
  rcases allCases C with rfl | rfl | rfl | rfl
  · change (ProbOracleComp.runWith (realAlgebraic sid t) (id <$> OTReal.network ∅ _ q
      (OTReal.Local.ofFS s)) ()).map Prod.fst = _
    rw [id_map, hf, PMF.pure_map]
    rfl
  · change (ProbOracleComp.runWith (realAlgebraic sid t) (id <$> OTReal.network {0} _ q
      (OTReal.Local.ofFS s)) ()).map Prod.fst = _
    rw [id_map, hf, PMF.pure_map]
    rfl
  · change (ProbOracleComp.runWith (realAlgebraic sid t) (ReceiverReal.schedule
      (Classical.choice ‹Nonempty P.Table›) q (ReceiverRealReads.Memory.ofFS s)) ()).map Prod.fst = _
    rw [hr, PMF.pure_map]
    cases q with
    | deliver i | inject i _ => fin_cases i <;> rfl
    | read => rfl
  · change (ProbOracleComp.runWith (realAlgebraic sid t) (id <$> OTReal.network Finset.univ _ q
      (OTReal.Local.ofFS s)) ()).map Prod.fst = _
    rw [id_map, hf, PMF.pure_map]
    rfl

/-- The classical backend that both native and local callers use for actual
party inputs and scheduling. Only the network schedule consults the target table. -/
def classicalKernel (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (t : FixedTables.Tables P)
    (q : (Fin 2 × BatchInput P) ⊕ Schedule P) (st : LocalState sid encS keyS k C) :
    PMF ((Option (OTOutput P.Output) ⊕ Option (FS.Message P)) × LocalState sid encS keyS k C) :=
  match q with
  | .inl (i,x) => PMF.pure (Prod.map Sum.inl id (partyKernel sid encS keyS k C i x st))
  | .inr q => (scheduleKernel sid encS keyS k C t q st).map (Prod.map Sum.inr id)


set_option maxHeartbeats 1200000 in
/-- The native real endpoint samples its original private tapes independently
of the shared setup. The extra unused receiver draw in the corrupt-receiver
case integrates out. -/
theorem stockInit (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) :
    (stock sid encS keyS k C).init.eval =
      (nativeSetup P Sid k).init.eval.bind fun g =>
        (recvCoinsS P keyS).eval.bind fun r =>
          (sendCoinsS P encS).eval.bind fun s =>
            PMF.pure (((), represent sid encS keyS k C
              (ReceiverFSFaithful.initialState (unpack g.lookup sid) r s)),g) := by
  rw [qgExecMachine_init]
  change ((do
    let g ← (nativeSetup P Sid k).init
    let st ← (bound sid encS keyS k C).init
    pure (((),st),g)) : ProbComp _).eval = _
  rw [ProbComp.eval_bind]
  apply congrArg (PMF.bind _)
  funext g
  rw [ProbComp.eval_bind]
  rcases allCases C with rfl | rfl | rfl | rfl
  · change ((do
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      pure ({sender := {coins := s}, r} : OTReal.Local P)) : ProbComp _).eval.bind
        (fun st => (pure (((),st),g) : ProbComp _).eval) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  · change ((do
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      pure ({sender := {coins := s}, r} : OTReal.Local P)) : ProbComp _).eval.bind
        (fun st => (pure (((),st),g) : ProbComp _).eval) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  · change (((fun s => ({coins := s} : ReceiverRealReads.Memory P)) <$> sendCoinsS P encS).eval.bind
      (fun st => (pure (((),st),g) : ProbComp _).eval)) =
        (recvCoinsS P keyS).eval.bind fun _ =>
          (sendCoinsS P encS).eval.bind fun s => PMF.pure (((),{coins := s}),g)
    rw [PMF.bind_const]
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  · change ((do
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      pure ({sender := {coins := s}, r} : OTReal.Local P)) : ProbComp _).eval.bind
        (fun st => (pure (((),st),g) : ProbComp _).eval) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl

end QromOT.BatchOT.Global.AuthenticatedReal
