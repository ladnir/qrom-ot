import QromOT.Efficiency.Simulator.Explicit.Controller
import QromOT.Efficiency.Simulator.Explicit.PassiveLive

/-! # Hosted passive transitions for the explicit simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting AuthenticatedLayout Receiver.Rows
open AuthenticatedForward (SetupState)
open ReceiverPhysicalTrigger (Size StockReg)
open ReceiverRuntime (Schedule)
open PassiveRuntime (Memory)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.Salt]
    [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

abbrev passiveStock (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (d : Defaults P) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (AuthenticatedForward.boundProtocol (P := P) sid)
    (Quantum.GlobalPort.routeAccess (passiveCore sid encS H d)) k (∅ : Finset (Fin 2))

theorem passive_stock_host {W : Type} (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (κ : ℕ) (e : Empty ↪ W) (q : Schedule P) (s : Memory H) (ot : BatchState P) (g : SetupState P Sid) :
    ((((passiveStock sid encS H d κ).host W).handle (.inr ⟨ .inl (.inr (.inr q)),e⟩)).run ((s,ot),g)) =
      (fun ((v,s'),(f,g')) => (Sum.inr v,((s',f),g'))) <$> passiveExecCode sid κ e (passiveSchedule d H q s) ot g := by
  unfold passiveExecCode
  erw [qgExecMachine_host_adv,QMachine.gLiftAdversary_handle_adv,Machine.runFrom_comp]
  simp only [Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
    Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts,
    passiveCore,StateT.run,ProbOracleComp.simulate_simulate,ProbOracleComp.simulate_map]
  repeat' erw [Machine.runFrom_map]
  have mm {A B D : Type} (f : A → B) (j : B → D)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      j <$> (f <$> p) = (fun x => j (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  let out := (passiveBelowSetup (P := P) (Sid := Sid) κ e).runFrom
    ((passiveBelowProtocol sid κ).runFrom (ProbOracleComp.simulate (passiveLiftAction sid)
      (passiveSchedule d H q s)) ot) g
  refine congrArg (fun f : (((Option (FS.Message P) × Memory H) × BatchState P) × SetupState P Sid) →
    AuthenticatedReceiver.Return P × ((Memory H × BatchState P) × SetupState P Sid) => f <$> out) ?_
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl

set_option maxHeartbeats 1500000

theorem passive_stock_eval {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ W) (m : Memory H) (ot : BatchState P)
    (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (passiveStock sid encS H d k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) =
    (ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid)) (passiveExecCode sid k e (passiveSchedule d H q m) ot g) (zeroExtend z (Size P Sid))).map
      (fun (((r,m'),ot',g'),z') => (Sum.inr r,((m',ot'),g'),z')) := by
  unfold QMachine.closedCall
  erw [passive_stock_host d, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

theorem passive_stock_call_eq {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (d₁ d₂ : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ W) (m : Memory H) (ot : BatchState P)
    (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (passiveStock sid encS H d₁ k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) =
    QMachine.closedCall (passiveStock sid encS H d₂ k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) := by
  rw [passive_stock_eval d₁, passive_stock_eval d₂, passive_live_schedule_eq sid k e d₁ H q m ot g z, passive_live_schedule_eq sid k e d₂ H q m ot g z]
  rfl

end QromOT.BatchOT.Global.SimQPTExplicit
