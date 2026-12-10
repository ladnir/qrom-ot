module

public import EchoOT.BatchOTq.Compact.ReceiverSchedule
public import EchoOT.BatchOTq.Compact.ReceiverTables
public import EchoOT.BatchOTq.Compact.ReceiverGates
public import EchoOT.BatchOTq.Compact.ReceiverBudget
public import EchoOT.BatchOTq.Compact.Interchange
public import EchoOT.BatchOTq.Compact.PassiveTables

/-! # Replacing both receiver simulator oracles inside the native ideal world -/

@[expose] public section

namespace EchoOT.BatchOTq.Compact.ReceiverCore

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Compact Cslib Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

open EchoOT.BatchOTq.Receiver.Glue EchoOT.BatchOTq.Receiver.Sim EchoOT.BatchOTq.Receiver.Hidden
  EchoOT.BatchOTq.Receiver.HiddenSpike Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.OutSalt]
  [Nonempty P.Offset]

/-- Every context of the closed native ideal world sees exactly the table-backed controller's
law with two independent compressed oracles. This also holds at other corruption sets. -/
theorem simRc_table_run (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simRc encS) κ C) (idealWorld (simRt encS) κ C) :=
  Interchange.idealWorld_congr (controller encS) (Parallel.congr (main_runEq P) (bind_runEq P)) κ C

/-- The private state of the audited receiver is distributed as the table-backed state
completed by an independent uniform opposite-tag table. -/
theorem simRt_initial (encS : ProbComp P.EncCoins) (κ : ℕ) :
    (simR P (rowsPart P encS) κ).init.eval = (simRt encS).init.eval.bind fun x =>
      (Probability.PMF.uniformOfFintype (WTab P)).map (withTables encS x.1 x.2.1 x.2.2) := by
  simp only [simR, kInitH, kInit, baseS, xH, simRt, withBackends, QMachine.comp,
    Parallel.keepRight, Parallel.pair, tableMain, tableBind, TableRO, controller,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
    PMF.map]
  simp only [PMF.bind_comm (Probability.PMF.uniformOfFintype P.Table)]
  simp only [PMF.bind_comm (Probability.PMF.uniformOfFintype P.BindTable)]
  simp only [PMF.bind_comm (Probability.PMF.uniformOfFintype (WTab P))]
  rfl

end EchoOT.BatchOTq.Compact.ReceiverCore
