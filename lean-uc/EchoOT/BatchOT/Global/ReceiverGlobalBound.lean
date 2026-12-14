import EchoOT.BatchOT.Global.ReceiverRealCompile
import EchoOT.BatchOT.Global.ReceiverRealShared
import EchoOT.BatchOT.Global.ReceiverIdealCompile
import EchoOT.BatchOT.Global.ReceiverDenseRun
import EchoOT.BatchOT.Global.ReceiverLocalSchedule

/-! # Real and ideal global executions with a corrupt receiver

The real endpoint exposes the public oracle to the sender and the receiver.
The ideal sender endpoint alone holds the capability to install the simulator's
packet binding. The environment uses the same public interface on both sides.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverGlobalBound
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FS FixedTables Programmable
open ReceiverIdealExchange (withAdapter)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The genuine ideal simulator and the final receiver hybrid have the same
law, including observations made before, during, and after the exchange. -/
theorem ideal_eq_local (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    ReceiverRuntime.execution sid encS Z κ z =
      (independentTables P Sid).eval.bind fun base =>
        ((withAdapter (P := P)).comp (Sim.Wid P (Glue.rowsPart P encS) κ)).run
          (ReceiverPublicCaller.caller sid base (Z κ z)) (ReceiverWide.prepare (Z.init κ z)) := by
  rw [ReceiverIdealExecution.execution_eq,ReceiverSessionLaw.resample sid]
  apply congrArg (PMF.bind _)
  funext base
  rw [ReceiverDenseRun.run encS κ (fun T => ReceiverLocalSchedule.schedule_match encS κ T)]
  apply congrArg (PMF.bind _)
  funext T
  apply congrArg (PMF.bind _)
  funext m
  let ghost : FS.State P := (FS.ReceiverExchange.real encS keyS κ).init.eval.support_nonempty.choose
  exact ReceiverIdealCompile.fixed_run sid encS base T ghost (Z κ z) _ (Z.init κ z)

/-- For any public environment and output event, the explicit global simulator
achieves the local clipped receiver bound. The budget counts superposition
queries to the public oracle across all session identifiers. -/
theorem receiver_real_ideal (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c)
    (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) (E : Set Bool)
    {Q : ℕ} (hZ : OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) (Z κ z) Q) :
    |((ReceiverReal.execution sid encS Z κ z).toOuterMeasure E).toReal -
      ((ReceiverRuntime.execution sid encS Z κ z).toOuterMeasure E).toReal| ≤
      Case.clippedReceiverBound H c Q Q := by
  let dummy := (recvCoinsS P keyS).eval.support_nonempty.choose
  rw [ReceiverReal.execution_eq_local sid encS keyS dummy,ideal_eq_local sid encS keyS]
  exact ReceiverPublicCaller.distance sid encS keyS hS H hc κ (Z κ z) (Z.init κ z) E hZ

set_option maxHeartbeats 1600000 in
/-- A single simulator, chosen before the public environment, for the
corrupt-receiver relay. Both executions use the canonical shared oracle.
Only the scoped ideal endpoint has access to its control interface. -/
theorem exists_simulator (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c) :
    ∃ sim, ∀ (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) (E : Set Bool)
        (Q : ℕ), OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) (Z κ z) Q →
      |((qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (ReceiverReal.protocol sid encS)
          ReceiverReal.adversary {1} Z κ z).toOuterMeasure E).toReal -
        ((SetupPorts.exec (GlobalLayout.canonicalSetup P Sid)
          (ReceiverWrite.endpoint (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) sid)
          sim {1} Z κ z).toOuterMeasure E).toReal| ≤ Case.clippedReceiverBound H c Q Q := by
  refine ⟨ReceiverRuntime.simulator sid encS,?_⟩
  intro Z κ z E Q hZ
  rw [← ReceiverReal.execution_eq_shared]
  exact receiver_real_ideal sid encS keyS hS H hc Z κ z E hZ

end EchoOT.BatchOT.Global.ReceiverGlobalBound
