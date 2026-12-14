import EchoOT.BatchOT.Global.M6SimQPTExplicitSenderStock
import EchoOT.BatchOT.Global.AuthSenderExecution

/-! # Initialized native execution of the explicit sender and passive simulators -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayMatch
open AuthReceiverReplayCaller CorruptSender Receiver.Rows

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem sender_stock_step (d : Defaults P) (sid : Sid) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (k : ℕ) (q : ReceiverRuntime.Schedule P) (e : Empty ↪ W)
    (m : SenderRuntime.Memory P) (ot : BatchState P) (g : Bank P Sid)
    (z : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (senderStock sid keyS cfg d k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (ReceiverPhysicalTrigger.Size P Sid)) =
      (AuthSender.kernel sid cfg q m ot g).map
      (fun ((v,m'),ot',g') => (Sum.inr v,((m',ot'),g'),zeroExtend z (ReceiverPhysicalTrigger.Size P Sid))) := by
  rw [sender_stock_eval d, sender_live_schedule_eq d sid k e cfg q m ot g z,
    AuthSender.eval_step sid k e cfg q m ot g z, PMF.map_comp]
  rfl
set_option maxHeartbeats 800000 in
theorem sender_stock_run {α : Type} (d : Defaults P) (sid : Sid) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (k : ℕ) (Y : ProbOracleComp (WidePorts P Sid W (LocalL P k) (LocalR P)) α)
    (z : DeviceState (Wires.card W) Ref Unit) :
    (senderStock sid keyS cfg d k).run Y z = (AuthSender.stock sid keyS cfg k).run Y z := by
  let M := senderStock sid keyS cfg d k
  let repr : AuthSender.Local P × Bank P Sid → M.State := id
  let adv := Quantum.GlobalPort.routeAccess (senderCore sid keyS cfg d)
  have hSetup : SetupLaws M repr (fun _ => True) := by
    refine ⟨?_,?_,fun _ _ _ _ _ => trivial⟩
    · intro c u g _
      simpa only [M,repr,id_eq,bankAnswer,answer_lookup] using
        AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol sid) adv k {0} c u g
    · intro c w u g _
      exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol sid) adv k {0} c w u g
  have hStep : ClassicalLaw (W := W) (Ref := Ref) M repr (AuthSender.nativeStep sid cfg) (fun _ => True) := by
    intro j e u g ρ _
    refine Eq.trans ?_ (AuthSender.closedClassical sid keyS cfg k j e u.1 u.2 g ρ)
    rcases u with ⟨m,ot⟩
    rcases j with ⟨i,x⟩ | ⟨i,x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · exact (sender_stock_step d sid keyS cfg k q e m ot g ρ).trans
        (AuthSender.closedSchedule sid keyS cfg k q e m ot g ρ).symm
  rw [AuthSender.run_native_kernel]
  rw [QMachine.run_eq_closedCall, show M.init.eval = (AuthSender.stock sid keyS cfg k).init.eval from rfl,
    AuthSender.stockInit_replay, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext x
  exact (runFrom_native M repr hSetup _ hStep (fun _ _ _ _ _ _ => trivial) Y
    (x.1,AuthSender.replayBank x) z trivial).symm

end EchoOT.BatchOT.Global.M6SimQPTExplicit
