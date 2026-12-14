import EchoOT.BatchOT.Global.ReceiverShadow
import EchoOT.BatchOT.Global.ReceiverHybridReply

/-! # The receiver's no-shadow hybrid and the global execution -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverHybridBridge

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable FourPort
open ReceiverHybridReply

variable {P : Params} {Sid K V : Type} {a b : ℕ} [DecidableEq Sid]

/-- The hybrid continuation invokes the actual fresh scoped receiver write. -/
def fire (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) : ReceiverShadow.Fire P Sid K V :=
  fun k g =>
    let r := installFresh g sid (.receiver (request k).1 (request k).2)
    (reply k r.1,r.2)

/-- The exact no-shadow representation of a native scheduler state. -/
def embed (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) (s : Local P Sid) :
    ReceiverShadow.RunState P Sid K V a b :=
  ⟨s.1.2,s.2,none,fire sid request reply⟩

def plainMachine (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) :=
  ReceiverShadow.machine L sid ((fun t => embed sid request reply (((), {}), {tables := t})) <$> sample)

private theorem handle_embed {W : Type} (L : Layout P Sid a b) (sid : Sid)
    (sample : ProbComp (Sid → FixedTables.Tables P)) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (init : ProbComp (ReceiverShadow.RunState P Sid K V a b))
    (q : QOp W ⊕ (Σ g, PublicExportL P K a b g ↪ W)) (s : Local P Sid) :
    ((((ReceiverShadow.machine L sid init).host W).handle q).run (embed sid request reply s)) =
      Prod.map _root_.id (embed sid request reply) <$>
        ((((publicScheduler L sample sid request reply id).host W).handle q).run s) := by
  rcases s with ⟨⟨⟨⟩,ot⟩,g⟩
  rcases q with op | ⟨q,e⟩
  · erw [QMachine.host_handle_inl,QMachine.host_handle_inl,Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr,QMachine.host_handle_inr]
    rcases q with (⟨i,x⟩ | k) | ⟨⟩
    · by_cases hi : i ∈ WriteExecution.receiverCorrupt <;>
        simp only [ReceiverShadow.machine, publicScheduler, scheduler, StateT.run, hi,
          ite_true, ite_false, ProbOracleComp.simulate_pure] <;> rfl
    · simp only [ReceiverShadow.machine, publicScheduler, scheduler, StateT.run,
        ProbOracleComp.simulate_pure]
      rfl
    · simp only [ReceiverShadow.machine, publicScheduler, scheduler, StateT.run,
        embed, id_eq, Option.getD_none, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      rfl

/-- The no-shadow machine and public native scheduler agree on each adaptive
execution from the embedded state, including its final classical state. -/
theorem runFrom_embed {W α : Type} (L : Layout P Sid a b) (sid : Sid)
    (sample : ProbComp (Sid → FixedTables.Tables P)) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (init : ProbComp (ReceiverShadow.RunState P Sid K V a b))
    (Y : ProbOracleComp (QPorts W (PublicExportL P K a b) (PublicExportSpec P K V)) α) (s : Local P Sid) :
    ((ReceiverShadow.machine L sid init).host W).runFrom Y (embed sid request reply s) =
      Prod.map _root_.id (embed sid request reply) <$> ((publicScheduler L sample sid request reply id).host W).runFrom Y s :=
  Machine.runFrom_map_state ((ReceiverShadow.machine L sid init).host W)
    ((publicScheduler L sample sid request reply id).host W) (embed sid request reply)
    (handle_embed L sid sample request reply init) Y s

theorem run_plain {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (Y : ProbOracleComp (QPorts W (PublicExportL P K a b) (PublicExportSpec P K V)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (plainMachine L sample sid request reply).run Y ρ = (publicScheduler L sample sid request reply id).run Y ρ := by
  rw [QMachine.run_of_init_map _ Y ρ sample (fun t => embed sid request reply (((), {}), {tables := t})) rfl,
    QMachine.run_of_init_map _ Y ρ sample (fun t => (((), {}), {tables := t})) rfl]
  congr 1
  funext t
  erw [runFrom_embed L sid sample request reply _ Y, Functor.map_map]
  rfl

/-- The stock global execution equals the no-shadow machine for every
public-only environment, including environments with adaptive triggers. -/
theorem qgExec_plain (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) K V
      (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ReceiverWrite.ClassicalL K))
    (κ : ℕ) (z : List Bool) :
    qgExec (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
      (fullSimulatorFor a b request reply) WriteExecution.receiverCorrupt
      (SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
        (ControlSpec := ControlSpec P Sid) Z) κ z =
      (plainMachine L sample sid request reply).run (Z κ z) (Z.init κ z) := by
  rw [qgExec_public_scheduler, run_plain]

/-- A private joint tape can select both the initial tables and the trigger
request map before running the actual global execution. -/
theorem qgExec_plain_average {T : Type} (μ : PMF T) (L : Layout P Sid a b)
    (sample : T → ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (request : T → K → ReceiverWrite.RequestWrite P) (reply : T → K → Bool → V)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) K V
      (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ReceiverWrite.ClassicalL K))
    (κ : ℕ) (z : List Bool) :
    (μ.bind fun t =>
      qgExec (fun _ => resource L (sample t)) (ReceiverWrite.endpoint a b sid)
        (fullSimulatorFor a b (request t) (reply t)) WriteExecution.receiverCorrupt
        (SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
          (ControlSpec := ControlSpec P Sid) Z) κ z) =
      μ.bind fun t => (plainMachine L (sample t) sid (request t) (reply t)).run (Z κ z) (Z.init κ z) :=
  congrArg (PMF.bind μ) (funext fun t => qgExec_plain L (sample t) sid (request t) (reply t) Z κ z)

abbrev PublicEnvironment (P : Params) (K V : Type) (a b : ℕ) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) K V
    (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ReceiverWrite.ClassicalL K)

/-- Each conditioned run is a stock global execution. Its request map is
fixed by private coins and salt, but its trigger input is chosen by the caller. -/
def stockMixture {Ξ : Type} [Nonempty P.Salt] (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp Ξ) (tables : Ξ → Sid → FixedTables.Tables P)
    (request : Ξ → P.Salt → K → ReceiverWrite.RequestWrite P) (reply : Ξ → P.Salt → K → Bool → V)
    (Z : PublicEnvironment P K V a b) (κ : ℕ) (z : List Bool) : PMF Bool :=
  coins.eval.bind fun x => ((ProbComp.uniform P.Salt).eval).bind fun n =>
    qgExec (fun _ => resource L (pure (tables x))) (ReceiverWrite.endpoint a b sid)
      (fullSimulatorFor a b (request x n) (reply x n)) WriteExecution.receiverCorrupt
      (SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
        (ControlSpec := ControlSpec P Sid) Z) κ z

theorem run_plain_initial_eq_stockMixture {Ξ : Type} [Nonempty P.Salt]
    (L : Layout P Sid a b) (sid : Sid) (coins : ProbComp Ξ)
    (tables : Ξ → Sid → FixedTables.Tables P)
    (request : Ξ → P.Salt → K → ReceiverWrite.RequestWrite P) (reply : Ξ → P.Salt → K → Bool → V)
    (Z : PublicEnvironment P K V a b) (κ : ℕ) (z : List Bool) :
    (ReceiverShadow.machine L sid (ReceiverShadow.initial coins fun x n =>
      ReceiverShadow.plain {tables := tables x} {} (fun salt => fire sid (request x salt) (reply x salt)) n)).run
      (Z κ z) (Z.init κ z) = stockMixture L sid coins tables request reply Z κ z := by
  rw [QMachine.run_eq_bind]
  simp only [ReceiverShadow.machine, ReceiverShadow.initial, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, stockMixture]
  apply congrArg (PMF.bind coins.eval)
  funext x
  apply congrArg (PMF.bind ((ProbComp.uniform P.Salt).eval))
  funext n
  rw [qgExec_plain]
  rw [QMachine.run_of_init_map _ _ _ (pure (tables x))
      (fun t => embed sid (request x n) (reply x n) (((), {}), {tables := t})) rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- The opening shadow and the conditioned native execution differ by at
most `2 Q / √|Salt|` for every event of every public environment with `Q`
wide public queries. Its initial quantum state is the one prescribed by `Z`. -/
theorem shadow_stock_distance {Ξ : Type} [Nonempty P.Salt]
    (L : Layout P Sid a b) (sid : Sid) (coins : ProbComp Ξ)
    (tables : Ξ → Sid → FixedTables.Tables P) (U : Ξ → P.BindTable)
    (request : Ξ → P.Salt → K → ReceiverWrite.RequestWrite P) (reply : Ξ → P.Salt → K → Bool → V)
    (Z : PublicEnvironment P K V a b) (κ : ℕ) (z : List Bool) {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost ReceiverShadow.publicCost) (Z κ z) Q)
    (E : Set Bool) :
    |(((ReceiverShadow.machine L sid (ReceiverShadow.initial coins fun x n =>
      ReceiverShadow.shadow L sid {tables := tables x} {} (U x) (fun salt => fire sid (request x salt) (reply x salt)) n)).run
        (Z κ z) (Z.init κ z)).toOuterMeasure E).toReal -
      ((stockMixture L sid coins tables request reply Z κ z).toOuterMeasure E).toReal| ≤
      2 * Q / √(Fintype.card P.Salt) := by
  rw [← run_plain_initial_eq_stockMixture L sid coins tables request reply Z κ z]
  exact ReceiverShadow.shadow_distance L sid coins (fun x => {tables := tables x}) U
    (fun x salt => fire sid (request x salt) (reply x salt)) (Z κ z) hQ (Z.init κ z) E

end EchoOT.BatchOT.Global.ReceiverHybridBridge
