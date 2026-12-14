import EchoOT.BatchOT.Global.ReceiverReal

/-! Use the public projection of the same shared setup in the real execution. -/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable GlobalLayout
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]

/-- Keep the canonical setup's state and initialization, and expose only its
public evaluator. The real protocol, relay and environment have no control
query constructor. -/
def publicSetup : QGlobalSetup (SetupL P Sid) PublicSpec := fun κ => {
  State := State P Sid
  init := (canonicalSetup P Sid κ).init
  handle := fun g => (canonicalSetup P Sid κ).handle (.inl g) }

theorem publicSetup_eval (κ : ℕ) (g : State P Sid) :
    ((((publicSetup (P := P) (Sid := Sid)) κ).handle .eval).run g) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) g))
      pure ((),g)) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem publicSetup_run_eq {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (κ : ℕ) (Y : ProbOracleComp (QPorts W (SetupL P Sid κ) PublicSpec) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((publicSetup (P := P) (Sid := Sid)) κ).run Y ρ =
      ((setup (P := P) (Sid := Sid)) κ).run Y ρ := by
  refine QMachine.run_eq_of_map (publicSetup κ) (setup κ) (fun g => g.tables) ?_ ?_ Y ρ
  · change (independentTables P Sid).eval =
      (((fun t => ({tables := t} : State P Sid)) <$> independentTables P Sid).eval.map State.tables)
    rw [ProbComp.eval_map, PMF.map_comp]
    exact (PMF.map_id _).symm
  · intro q g
    cases q
    rw [publicSetup_eval]
    change (fun x : Unit × State P Sid => (x.1,x.2.tables)) <$>
      (WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) g)) >>= fun _ => pure ((),g)) =
      (WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) {tables := g.tables})) >>=
        fun _ => pure ((),g.tables))
    rw [map_bind]
    rfl

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The literal stock execution can use the canonical setup's public
projection, with its own initialization and flags, for every environment. -/
theorem execution_eq_shared (sid : Sid) (encS : ProbComp P.EncCoins)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool) :
    execution sid encS Z κ z =
      qgExec (publicSetup (P := P) (Sid := Sid)) (protocol sid encS) adversary {1} Z κ z := by
  unfold execution qgExec qgExecMachine
  apply QMachine.run_comp_congr
  intro Y ρ
  exact (publicSetup_run_eq κ Y ρ).symm

end EchoOT.BatchOT.Global.ReceiverReal
