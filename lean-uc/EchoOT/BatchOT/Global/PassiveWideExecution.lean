import EchoOT.BatchOT.Global.PassiveMixture
import EchoOT.BatchOT.Global.PassiveLocalRun
import EchoOT.BatchOT.Global.OTSampleCaller

/-! # The honest ideal qgExec as one four-port OT experiment -/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveWideExecution
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FixedTables Programmable GlobalLayout
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The passive simulator in the actual global execution can be compared
against the local theorem using the same sampled caller as the real
protocol and lattice reduction. -/
theorem ideal_eq_local (sid : Sid) (encS : ProbComp P.EncCoins) (H : Receiver.Rows.RowHiding P)
    (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
      (PassiveRuntime.simulator sid encS H) ∅ Z κ z =
        (PassiveView.raw encS H κ).run (OTSampleCaller.caller sid (Z κ z))
          (ReceiverWide.prepare (Z.init κ z)) := by
  let keyS : ProbComp P.KeyCoins := pure P.keyLaw.support_nonempty.choose
  let ghost : FS.State P := (FS.protocol P encS keyS κ ∅).init.eval.support_nonempty.choose
  rw [OTSampleCaller.run,PassiveFlat.execution_mixed sid encS H ghost]
  apply congrArg (PMF.bind _)
  funext base
  rw [QMachine.run_eq_closedCall]
  erw [PassiveView.raw_init encS H κ]
  apply congrArg (PMF.bind _)
  funext T
  apply congrArg (PMF.bind _)
  funext c
  exact (PassiveLocal.fixed_run encS H κ (ReceiverPublicCaller.caller sid base (Z κ z))
    (ReceiverWide.prepare (Z.init κ z)) T (PassiveView.view H c T c.ρ)).symm

end EchoOT.BatchOT.Global.PassiveWideExecution
