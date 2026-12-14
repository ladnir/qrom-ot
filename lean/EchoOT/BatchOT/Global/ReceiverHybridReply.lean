import EchoOT.BatchOT.Global.WriteExecution

/-! # Exact scheduling of the receiver's global oracle write -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverHybridReply

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable WriteExecution FourPort

variable {P : Params} {Sid K V : Type} {a b : ℕ} [DecidableEq Sid]

abbrev Reg := (Empty ⊕ Empty) ⊕ Empty
abbrev Local (P : Params) (Sid : Type) := (Unit × BatchState P) × State P Sid
abbrev ExportL (P : Params) (Sid K : Type) (a b : ℕ) :=
  Sum.elim (Sum.elim (LP P) (fun _ : K => Empty)) (Lend P Sid a b)
abbrev ExportSpec (P : Params) (Sid K V : Type) :=
  execSpec 2 (BatchInput P) (OTOutput P.Output) K V ⊕ₒ Spec P Sid

/-- The stock receiver write activation accepts a caller trigger, while the
private controller determines the packet and digest through its request map. -/
def simulatorFor (a b : ℕ) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (ReceiverWrite.Back P) ReceiverWrite.Reply
      K V (fun _ => PublicLend a b) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (ReceiverWrite.Back P)) (ReceiverWrite.ClassicalL K) where
  Reg _ := Empty
  machine _ _ := {
    State := Unit
    init := pure ()
    handle k := fun _ => do
      let req := request k
      let r ← ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Empty)
          (Sum.elim (Sum.elim (LP P) (fun _ : ReceiverWrite.Back P => Empty)) (PublicLend a b))
          (netSpec (RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P))
            (RoutedNetR (OTOutput P.Output) ReceiverWrite.Reply) ⊕ₒ PublicSpec))
        (.inr ⟨.inl (.inr (.inr req)), (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
      let ok := match r with | .inr (.inr yes) => yes | _ => false
      return (reply k ok, ()) }

abbrev fullSimulatorFor (a b : ℕ) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) :=
  SetupPorts.liftAdversary (ControlSpec := ControlSpec P Sid)
    (ControlL := fun _ => ControlLend P Sid) (simulatorFor a b request reply)

abbrev stockMachine (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) (κ : ℕ) :=
  qgExecMachine (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
    (fullSimulatorFor a b request reply) κ receiverCorrupt

/-- A scheduler with a separate read view of the global tables. The state updated by
the trusted installation is the underlying setup state, including its write budget. -/
def scheduler (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (visible : State P Sid → State P Sid) :
    QMachine Reg (fun _ : Empty => Empty) OracleSpec.empty (ExportL P Sid K a b) (ExportSpec P Sid K V) where
  State := Local P Sid
  init := (fun t => (((), ({} : BatchState P)), ({tables := t} : State P Sid))) <$> sample
  handle
    | .inl (.inl (i,x)) => fun s =>
      if i ∈ receiverCorrupt then pure (none,s)
      else
        let r := inputStep i x s.1.2
        pure (r.1,(((),r.2),s.2))
    | .inl (.inr k) => fun s =>
      let r := installFresh s.2 sid (.receiver (request k).1 (request k).2)
      pure (reply k r.1,(s.1,r.2))
    | .inr (.inl .eval) => fun s => do
      evalOn Function.Embedding.inr (xorGate (answer L (visible s.2)))
      pure ((),s)
    | .inr (.inr c) => fun s =>
      let r := controlStep c s.2
      pure (r.1,(s.1,r.2))

private theorem stock_init (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) (κ : ℕ) :
    (stockMachine L sample sid request reply κ).init = (scheduler L sample sid request reply id).init := by
  erw [qgExecMachine_init]
  simp only [resource, ReceiverWrite.endpoint, ReceiverWrite.localEndpoint, fullSimulatorFor, simulatorFor,
    SetupPorts.liftAdversary, SetupPorts.scopeProtocol, scheduler,
    map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

private theorem stock_handle {W : Type} (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P)) (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (κ : ℕ) (q : QOp W ⊕ (Σ g, ExportL P Sid K a b g ↪ W)) (s : Local P Sid) :
    (((stockMachine L sample sid request reply κ).host W).handle q).run s =
      (((scheduler L sample sid request reply id).host W).handle q).run s := by
  rcases s with ⟨⟨⟨⟩,s⟩,g⟩
  rcases q with op | ⟨q,e⟩
  · rfl
  rcases q with (q | q) | (q | q)
  · rcases q with ⟨i,x⟩
    by_cases hi : i ∈ receiverCorrupt
    · erw [qgExecMachine_host_party_of_mem (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
        (fullSimulatorFor a b request reply) κ receiverCorrupt hi]
      change _ = ProbOracleComp.simulate _ (if i ∈ receiverCorrupt then pure _ else _)
      simp [hi]
      rfl
    · erw [qgExecMachine_host_party_of_notMem (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
        (fullSimulatorFor a b request reply) κ receiverCorrupt hi]
      rw [ReceiverWrite.endpoint_input]
      change _ = ProbOracleComp.simulate _ (if i ∈ receiverCorrupt then pure _ else _)
      simp [hi]
      rfl
  · erw [qgExecMachine_host_adv]
  · rcases q with ⟨⟩
    erw [host_public_gate (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
      (fullSimulatorFor a b request reply) receiverCorrupt (.inl .eval) e
      (Function.Embedding.refl _) () s g () (xorGate (answer L g)) rfl]
  · erw [qgExecMachine_host_setup]

/-- The scheduler and the stock composition have the same hosted interface,
on all states and all wire lendings. -/
theorem host_scheduler {W : Type} (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P)) (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (κ : ℕ) :
    (stockMachine L sample sid request reply κ).host W =
      (scheduler L sample sid request reply id).host W := by
  exact congrArg₂ (fun (i : ProbComp (Local P Sid)) h => {
      State := Local P Sid
      init := i
      handle := h } : _ → _ → Machine (Quantum.ClosedPorts (W ⊕ Reg))
        (QPorts W (ExportL P Sid K a b) (ExportSpec P Sid K V)))
    (stock_init L sample sid request reply κ)
    (funext fun q => funext fun s => stock_handle L sample sid request reply κ q s)

/-- Literal stock execution from any public-only environment equals running
the scheduler with its normal read view. The environment may adaptively
interleave queries, measurements, writes requests and party requests. -/
theorem qgExec_scheduler (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) K V
      (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ReceiverWrite.ClassicalL K))
    (κ : ℕ) (z : List Bool) :
    let Z' := SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
      (ControlSpec := ControlSpec P Sid) Z
    qgExec (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
      (fullSimulatorFor a b request reply) receiverCorrupt Z' κ z =
      (scheduler L sample sid request reply id).run (Z' κ z) (Z'.init κ z) := by
  dsimp only
  unfold qgExec QMachine.run
  erw [host_scheduler L sample sid request reply κ]
  rfl

abbrev PublicExportL (P : Params) (K : Type) (a b : ℕ) :=
  Sum.elim (Sum.elim (LP P) (fun _ : K => Empty)) (PublicLend a b)
abbrev PublicExportSpec (P : Params) (K V : Type) :=
  execSpec 2 (BatchInput P) (OTOutput P.Output) K V ⊕ₒ PublicSpec

/-- The same scheduler restricted to the ports available to the environment. -/
def publicScheduler (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (visible : State P Sid → State P Sid) :
    QMachine Reg (fun _ : Empty => Empty) OracleSpec.empty
      (PublicExportL P K a b) (PublicExportSpec P K V) where
  State := Local P Sid
  init := (scheduler L sample sid request reply visible).init
  handle
    | .inl q => (scheduler L sample sid request reply visible).handle (.inl q)
    | .inr q => (scheduler L sample sid request reply visible).handle (.inr (.inl q))

private theorem scheduler_runFrom_public {W α : Type} (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P)) (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (visible : State P Sid → State P Sid)
    (Y : ProbOracleComp (QPorts W (PublicExportL P K a b) (PublicExportSpec P K V)) α) (s : Local P Sid) :
    ((scheduler L sample sid request reply visible).host W).runFrom
      (ProbOracleComp.simulate SetupPorts.includePublic Y) s =
        ((publicScheduler L sample sid request reply visible).host W).runFrom Y s := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure x => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    conv_lhs => erw [Machine.runFrom_bind, Machine.runFrom_sample]
    conv_rhs => erw [Machine.runFrom_bind, Machine.runFrom_sample]
    simp only [bind_map_left]
    exact bind_congr fun i => ih i s
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind]
    conv_lhs => erw [Machine.runFrom_bind]
    conv_rhs => erw [Machine.runFrom_bind]
    have h :
        ((scheduler L sample sid request reply visible).host W).runFrom
          (ProbOracleComp.simulate SetupPorts.includePublic (ProbOracleComp.query q)) s =
        ((publicScheduler L sample sid request reply visible).host W).runFrom (ProbOracleComp.query q) s := by
      erw [ProbOracleComp.simulate_query]
      rcases q with _ | ⟨q,e⟩
      · rfl
      · cases q <;> rfl
    erw [h]
    exact bind_congr fun t => ih t.1 t.2

/-- Arbitrary public environments run directly against the restricted scheduler.
The environment can choose its trigger input after earlier observations. -/
theorem qgExec_public_scheduler (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) K V
      (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ReceiverWrite.ClassicalL K))
    (κ : ℕ) (z : List Bool) :
    qgExec (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
      (fullSimulatorFor a b request reply) receiverCorrupt
      (SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
        (ControlSpec := ControlSpec P Sid) Z) κ z =
      (publicScheduler L sample sid request reply id).run (Z κ z) (Z.init κ z) := by
  rw [qgExec_scheduler]
  unfold QMachine.run Machine.link
  congr 2
  apply bind_congr
  intro s
  exact congrArg (fun p => Prod.fst <$> p)
    (scheduler_runFrom_public L sample sid request reply id (Z κ z) s)

/-- Conditioning on an arbitrary joint private tape and averaging afterward does
not change the scheduler reduction. The tape may choose both the setup sampler
and the request map used by the simulator. -/
theorem qgExec_public_scheduler_average {T : Type} (μ : PMF T)
    (L : Layout P Sid a b) (sample : T → ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : T → K → ReceiverWrite.RequestWrite P) (reply : T → K → Bool → V)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) K V
      (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ReceiverWrite.ClassicalL K))
    (κ : ℕ) (z : List Bool) :
    (μ.bind fun t =>
      qgExec (fun _ => resource L (sample t)) (ReceiverWrite.endpoint a b sid)
        (fullSimulatorFor a b (request t) (reply t)) receiverCorrupt
        (SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
          (ControlSpec := ControlSpec P Sid) Z) κ z) =
      μ.bind fun t => (publicScheduler L (sample t) sid (request t) (reply t) id).run (Z κ z) (Z.init κ z) := by
  exact congrArg (PMF.bind μ) (funext fun t => qgExec_public_scheduler L (sample t) sid (request t) (reply t) Z κ z)

end EchoOT.BatchOT.Global.ReceiverHybridReply
