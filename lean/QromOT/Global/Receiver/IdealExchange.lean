import QromOT.Global.Receiver.Ideal
import QromOT.Security.OracleSimulation.ReceiverMatch
import QromOT.Security.FiatShamir.Receiver.Counts

/-! # Replace the local proof simulator by the table-backed receiver controller -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverIdealExchange
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Receiver Compact FS FS.ReceiverExchange

variable {P : Params} [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]
  [Nonempty P.Seed] {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev withAdapter := (adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

/-- Place the actual table-backed interactive controller under the FS adapter.
Delayed sampling of the opposite tags is exact for every adaptive caller. -/
theorem table_run (encS : ProbComp P.EncCoins) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((withAdapter (P := P)).comp (Sim.Wid P (Glue.rowsPart P encS) κ)).run Y ρ =
      ((withAdapter (P := P)).comp (idealWorld (ReceiverCore.simRt encS) κ {1})).run Y ρ := by
  rw [QMachine.run_comp, QMachine.run_comp]
  exact (ReceiverCore.denseDelayed_run encS κ {1} _ _).trans
    (ReceiverCore.simRt_delayed_run encS κ {1} _ _).symm

/-- Injection semantics with a persistent ideal functionality. A fresh sender
offer may arrive at any external activation. Each internal injection threads
the very same OT state into the rest of the FS exchange. -/
def inject (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P) :
    (q : Flight P) → ReceiverCore.Memory P × BatchState P →
      PMF (NetR P × (ReceiverCore.Memory P × BatchState P))
  | f, (mem,ot) => ReceiverIdeal.send encS T mem ot f

omit [Nonempty P.Salt] [Nonempty P.Seed] [Nonempty P.OutSalt] in
theorem exchange_send (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (mem : ReceiverCore.Memory P) (ot : BatchState P) (m : FS.Message P) :
    ProbOracleComp.runWith (inject encS T) (exchange ⟨T.first,T.challenge⟩ m) (mem,ot) =
      ReceiverIdeal.process encS T mem ot m := by
  rw [exchange, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ReceiverIdeal.process]
  apply congrArg (PMF.bind _)
  funext ⟨out,core,ot'⟩
  cases m <;> cases out <;> try cases ‹Flight P›
  all_goals simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, inject, ← PMF.bind_pure_comp]
  rfl

end QromOT.BatchOT.Global.ReceiverIdealExchange
