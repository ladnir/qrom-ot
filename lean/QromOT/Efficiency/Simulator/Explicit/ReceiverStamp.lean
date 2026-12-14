import QromOT.Efficiency.Simulator.Explicit.Controller
import QromOT.Efficiency.Simulator.SparseStamp
import QromOT.Efficiency.Simulator.Explicit.ReceiverWords

/-! # Exact stamping and elementary lowering of the explicit receiver source -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting CertifiedProfile BasisGates SimQPT CertifiedSimLower

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

abbrev receiverScoped (sid : Sid) (encS : ProbComp P.EncCoins) (d : Defaults P) :=
  CertifiedSimLowerExec.lowerScoped (receiverCore sid encS d)

theorem explicit_receiver_stamp (sid : Sid) (encS : ProbComp P.EncCoins) (d : Defaults P)
    (j : ℕ) (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    ((((Quantum.GlobalPort.routeAccess (receiverScoped sid encS d)) j {1}).handle (.inr q)).run s) =
      (fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (replace load)
        (stampedRuntime sid {1} (receiverSchedule d sid encS q s)) := by
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _
    ((fun x => (Sum.inr x.1,x.2)) <$> ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1})
      (receiverSchedule d sid encS q s))) = _
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, stamp_replace]
  rfl

theorem explicit_receiver_routed (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (d : Defaults P)
    (j : ℕ) :
    (Quantum.GlobalPort.routeAccess (controller sid encS keyS cfg H d)) j {1} =
      (Quantum.GlobalPort.routeAccess (receiverScoped sid encS d)) j {1} := by
  simp only [controller, CertifiedSimLowerExec.lowerScoped, rawController, receiverScoped,
    Quantum.GlobalPort.routeAccess]
  rfl
end QromOT.BatchOT.Global.SimQPTExplicit
