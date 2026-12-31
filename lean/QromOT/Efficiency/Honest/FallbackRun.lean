import QromOT.Efficiency.Honest.Fallback
import QromOT.Global.Authenticated.Honest.NativeReplay

/-! # The real protocol with an explicit fallback on the live native setup -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFallbackRun

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverReal ReceiverRealReads AuthenticatedLayout HonestQPTFallback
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


abbrev bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table) :=
  Quantum.GlobalPort.bindTarget (rawProtocol sid encS keyS d)

abbrev stock (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) :=
  qgExecMachine (nativeSetup P Sid) (bound sid encS keyS d)
    (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)) k C

omit [DecidableEq Sid] in
private theorem bound_schedule (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P)
    (st : AuthenticatedReal.LocalState sid encS keyS k C) :
    (((bound sid encS keyS d k C).handle (.inr q)).run st) =
      ProbOracleComp.simulate (fun a => ProbOracleComp.simulate (tagImport sid k (endpointParty q))
        (interpret (Lend := Empty) sid a)) (scheduleCode sid encS keyS k C d q st) := by
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ (ProbOracleComp.simulate _ _)) =
    ProbOracleComp.simulate _ _
  simp only [ProbOracleComp.simulate_simulate]
  congr 1
  funext a
  cases q <;> rcases a with ⟨j,x⟩ | req <;> rfl


set_option maxHeartbeats 1600000 in
private theorem stock_host_schedule {W : Type} (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table) (k : ℕ) (C : Finset (Fin 2))
    (q : Schedule P) (e : Empty ↪ W) (st : AuthenticatedReal.LocalState sid encS keyS k C) (g : SetupState P Sid) :
    ((((stock sid encS keyS d k C).host W).handle (.inr ⟨.inl (.inr (.inr q)),e⟩)).run (((),st),g)) =
      (fun (x,s) => (Sum.inr x,(((),s),g))) <$>
        ProbOracleComp.simulate (wireMap stockWires.toEmbedding)
          (ProbOracleComp.simulate (closedAction sid (unpack g.lookup))
            (scheduleCode sid encS keyS k C d q st)) := by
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
      (scheduleCode sid encS keyS k C d q st)) g = _
  erw [mount_code, ProbOracleComp.simulate_simulate]
  repeat' erw [mm]
  rfl


set_option maxHeartbeats 2400000 in
theorem closed_kernel {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (e : Empty ↪ W)
    (st : AuthenticatedReal.LocalState sid encS keyS k C)
    (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS d k C).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((((),st),g),zeroExtend ρ (Wires.card (StockReg P Sid))) =
    (ProbOracleComp.runWith (realAlgebraic sid (unpack g.lookup))
      (scheduleCode sid encS keyS k C d q st) ()).map
      (fun ((x,s),_) => (Sum.inr x,(((),s),g),zeroExtend ρ (Wires.card (StockReg P Sid)))) := by
  unfold QMachine.closedCall
  erw [stock_host_schedule, ProbOracleComp.runWith_map, run_closedProgram_stockWires]
  simp only [PMF.map_comp]
  rfl


set_option maxHeartbeats 2400000 in
/-- Each scheduled activation preserves the original result and zeroed
scratch on the live native setup. The default is only used in the syntax of
the bounded word interpreter. -/
theorem closed_schedule {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d d' : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (e : Empty ↪ W)
    (st : AuthenticatedReal.LocalState sid encS keyS k C)
    (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) (r : RecvCoins P) :
    -- The result type is independent of the fallback. Pin it here so that
    -- elaboration never needs to compare the two composed machine states.
    @Eq (PMF (RoutedNetR (OTOutput P.Output) (Option (FS.Message P)) ×
      ((Unit × AuthenticatedReal.LocalState sid encS keyS k C) × SetupState P Sid) ×
      DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit))
    ((stock sid encS keyS d k C).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((((),st),g),zeroExtend ρ (Wires.card (StockReg P Sid))))
    ((stock sid encS keyS d' k C).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((((),st),g),zeroExtend ρ (Wires.card (StockReg P Sid)))) := by
  have hl := closed_kernel (W := W) (Ref := Ref) sid encS keyS d k C q e st g ρ
  have hr := closed_kernel (W := W) (Ref := Ref) sid encS keyS d' k C q e st g ρ
  let output (v : (Option (FS.Message P) × AuthenticatedReal.LocalState sid encS keyS k C) × Unit) :=
    ((Sum.inr v.1.1 : RoutedNetR (OTOutput P.Output) (Option (FS.Message P))),
      (((),v.1.2),g),zeroExtend ρ (Wires.card (StockReg P Sid)))
  have he := congrArg (PMF.map output) (schedule_fallback_irrel sid encS keyS k C q st (unpack g.lookup) r d d')
  exact hl.trans (he.trans hr.symm)

end QromOT.BatchOT.Global.HonestQPTFallbackRun
