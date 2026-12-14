import QromOT.Efficiency.Simulator.Explicit.ReceiverRun
import QromOT.Efficiency.Simulator.Explicit.OtherRun

/-! # Explicit simulator preserves the initialized authenticated OT execution -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedReceiver AuthenticatedAbsorb
open AuthReceiverReplayCaller

variable {P : Params} {Sid AQ AR : Type} {LA : ℕ → AQ → Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
    [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

set_option maxHeartbeats 650000 in
theorem raw_exec_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (d : Defaults P)
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (compSim A (rawController sid encS keyS cfg H d)) C Z k z =
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (compSim A (CertifiedSimBudget.controller sid encS keyS cfg H)) C Z k z := by
  rw [AuthenticatedAbsorb.exec_compSim,AuthenticatedAbsorb.exec_compSim]
  unfold Quantum.GlobalPort.exec qgExec
  rw [bindEnv_scopedJoint A C Z k z]
  have h : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  rcases h C with rfl | rfl | rfl | rfl
  · exact passive_stock_run d sid encS H k (joint A ∅ Z k z) ((joint A ∅ Z).init k z)
  · exact sender_stock_run d sid keyS cfg k (joint A {0} Z k z) ((joint A {0} Z).init k z)
  · exact receiver_stock_run d sid encS k (joint A {1} Z k z) (joint_permitted sid {1} A Z k z)
      ((joint A {1} Z).init k z)
  · rfl
theorem exec_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (d : Defaults P)
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (compSim A (controller sid encS keyS cfg H d)) C Z k z =
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedOT.simulator sid encS keyS cfg H A) C Z k z := by
  rw [controller,CertifiedSimLowerExec.exec_eq, CertifiedSimBudget.simulator_eq]
  exact raw_exec_eq sid encS keyS cfg H d A C Z k z

end QromOT.BatchOT.Global.SimQPTExplicit
