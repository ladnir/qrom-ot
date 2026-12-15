import QromOT.Efficiency.Simulator.Explicit.SenderStock
import QromOT.Global.Authenticated.Sender.Execution

/-! # Initialized native execution of the explicit sender and passive simulators -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayMatch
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
  -- Reduce the pure inputs at the handler and use the proved schedule
  -- transition for the only branch that runs the sender simulator.
  have hStep : ClassicalLaw (W := W) (Ref := Ref) M repr (AuthSender.nativeStep sid cfg) (fun _ => True) := by
    intro j e u g ρ _
    rcases u with ⟨m,ot⟩
    rcases j with ⟨i,x⟩ | ⟨i,x⟩ | q
    · simp only [AuthSender.nativeStep, PMF.pure_map, placeState, repr, id_eq]
      apply ReceiverIdealExecution.closedParty
      rcases fin_two_cases i with rfl | rfl <;> rfl
    · simp only [AuthSender.nativeStep, PMF.pure_map, placeState, repr, id_eq]
      apply ReceiverIdealExecution.closedParty
      rfl
    · simp only [AuthSender.nativeStep, PMF.map_comp, placeState, repr, id_eq]
      exact sender_stock_step d sid keyS cfg k q e m ot g ρ
  -- Expand only initialization, leaving both controllers opaque.
  have hi := AuthSender.stockInit_replay sid keyS cfg k
  erw [qgExecMachine_init] at hi
  rw [AuthSender.run_native_kernel, QMachine.run_eq_closedCall]
  erw [qgExecMachine_init, hi, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext x
  exact (runFrom_native M repr hSetup _ hStep (fun _ _ _ _ _ _ => trivial) Y
    (x.1,AuthSender.replayBank x) z trivial).symm

end QromOT.BatchOT.Global.SimQPTExplicit
