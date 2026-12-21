import QromOT.Efficiency.Simulator.Explicit.Controller
import QromOT.Efficiency.Simulator.Explicit.SenderLive

/-! # Hosted sender transitions for the explicit simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting AuthenticatedLayout CorruptSender
open AuthenticatedForward (SetupState StockReg)
open ReceiverPhysicalTrigger (Size)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

abbrev senderStock (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (d : Defaults P) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (AuthenticatedForward.boundProtocol (P := P) sid)
    (Quantum.GlobalPort.routeAccess (senderCore sid keyS cfg d)) k ({0} : Finset (Fin 2))

theorem sender_stock_host {V : Type} (d : Defaults P) (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (k : ℕ) (q : Schedule P) (e : Empty ↪ V) (m : SenderRuntime.Memory P)
    (ot : BatchState P) (g : SetupState P Sid) :
    ((((senderStock s keyS cfg d k).host V).handle (.inr ⟨.inl (.inr (.inr q)), e⟩)).run ((m, ot), g)) =
      (fun ((v, m'), ot', g') => (Sum.inr v, ((m', ot'), g'))) <$>
        AuthSender.host s k e (ProbOracleComp.simulate (AuthSender.redirect s {0}) (senderSchedule d s cfg q m)) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  simp only [Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
    Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts,
    senderCore, StateT.run]
  erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_simulate]
  unfold AuthSender.host
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (g : B → C)
      (p : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  simp only [ProbOracleComp.simulate_simulate]
  let out := (AuthSender.belowSetup (P := P) (Sid := Sid) k e).runFrom
    ((AuthSender.belowProtocol s k).runFrom (ProbOracleComp.simulate (fun q =>
      AuthSender.liftRuntime s |> fun tr => ProbOracleComp.simulate tr (AuthSender.redirect s {0} q))
      (senderSchedule d s cfg q m)) ot) g
  refine congrArg (fun f : (((Option (FS.Message P) × SenderRuntime.Memory P) × BatchState P) ×
    SetupState P Sid) → AuthenticatedReceiver.Return P × ((SenderRuntime.Memory P × BatchState P) ×
      SetupState P Sid) => f <$> out) ?_
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl

set_option maxHeartbeats 1500000

theorem sender_stock_eval {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
    (d : Defaults P) (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (m : SenderRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) (z : DeviceState (Wires.card V) Ref Unit) :
    QMachine.closedCall (senderStock sid keyS cfg d k) V Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) =
    (AuthSender.eval sid k e (senderSchedule d sid cfg q m) ot g (zeroExtend z (Size P Sid))).map
      (fun (((r,m'),ot',g'),z') => (Sum.inr r,((m',ot'),g'),z')) := by
  unfold QMachine.closedCall
  erw [sender_stock_host d, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

theorem sender_stock_call_eq {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
    (d₁ d₂ : Defaults P) (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (m : SenderRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) (z : DeviceState (Wires.card V) Ref Unit) :
    QMachine.closedCall (senderStock sid keyS cfg d₁ k) V Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) =
    QMachine.closedCall (senderStock sid keyS cfg d₂ k) V Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) := by
  rw [sender_stock_eval d₁, sender_stock_eval d₂, sender_live_schedule_eq d₁ sid k e cfg q m ot g z, sender_live_schedule_eq d₂ sid k e cfg q m ot g z]

end QromOT.BatchOT.Global.SimQPTExplicit
