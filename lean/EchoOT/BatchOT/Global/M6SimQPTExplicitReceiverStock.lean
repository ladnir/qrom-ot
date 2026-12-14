import EchoOT.BatchOT.Global.M6SimQPTExplicitController
import EchoOT.BatchOT.Global.M6SimQPTExplicitScheduleLive

/-! # Hosted receiver transitions for the explicit simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting AuthenticatedLayout
open AuthenticatedForward (SetupState StockReg Access redirect)
open ReceiverPhysicalTrigger (Size)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid V : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

abbrev receiverStock (sid : Sid) (encS : ProbComp P.EncCoins) (d : Defaults P) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (AuthenticatedForward.boundProtocol (P := P) sid)
    (Quantum.GlobalPort.routeAccess (receiverCore sid encS d)) k ({1} : Finset (Fin 2))

private theorem receiver_stock_host (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) :
    ((((receiverStock sid encS d k).host V).handle (.inr ⟨.inl (.inr (.inr q)), e⟩)).run ((m, ot), g)) =
      (fun ((v, m'), ot', g') => (Sum.inr v, ((m', ot'), g'))) <$>
        receiverHost sid k e (receiverSchedule d sid encS q m) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  have h :
      ((((Quantum.GlobalPort.routeAccess (receiverCore sid encS d)) k {1}).handle
        (.inr q)).run m) =
        (fun (r, m') => (Sum.inr r, m')) <$>
          ProbOracleComp.simulate (Quantum.GlobalPort.stamp (Access sid {1}))
            (ProbOracleComp.simulate (redirect sid {1}) (receiverSchedule d sid encS q m)) := by
    change ProbOracleComp.simulate _ ((fun (r, m') => (Sum.inr r, m')) <$>
      ProbOracleComp.simulate (redirect sid {1}) (receiverSchedule d sid encS q m)) = _
    erw [ProbOracleComp.simulate_map]
  erw [h,ProbOracleComp.simulate_map]
  unfold receiverHost AuthenticatedForward.hostRuntime
  erw [ProbOracleComp.simulate_simulate (handler := Quantum.GlobalPort.stamp (Access sid {1}))]
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (h : B → C)
      (p : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) A) :
      h <$> (f <$> p) = (fun x => h (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  have hm {A B : Type} (p : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) A)
      (f h : A → B) (he : f = h) : f <$> p = h <$> p := by rw [he]
  refine hm _ _ _ ?_
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl


set_option maxHeartbeats 1500000

theorem receiver_stock_eval {Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
    (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) (z : DeviceState (Wires.card V) Ref Unit) :
    QMachine.closedCall (receiverStock sid encS d k) V Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) =
    (evalReceiver sid k e (receiverSchedule d sid encS q m) ot g z).map
      (fun (((r,m'),ot',g'),z') => (Sum.inr r,((m',ot'),g'),z')) := by
  unfold QMachine.closedCall
  erw [receiver_stock_host d, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

theorem receiver_stock_call_eq {Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
    (d₁ d₂ : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) (z : DeviceState (Wires.card V) Ref Unit) :
    QMachine.closedCall (receiverStock sid encS d₁ k) V Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) =
    QMachine.closedCall (receiverStock sid encS d₂ k) V Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (Size P Sid)) := by
  rw [receiver_stock_eval d₁, receiver_stock_eval d₂, receiver_live_schedule_eq d₁ sid k e encS q m ot g z, receiver_live_schedule_eq d₂ sid k e encS q m ot g z]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
