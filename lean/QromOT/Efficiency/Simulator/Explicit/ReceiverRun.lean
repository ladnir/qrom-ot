import QromOT.Efficiency.Simulator.Explicit.ReceiverStock
import QromOT.Global.Authenticated.Receiver.IdealEnd

/-! # Initialized native execution of the explicit corrupt-receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayCaller AuthReceiverReplayLegacy
open AuthReceiverReplayMatch
open AuthenticatedForward (SetupState)
open ReceiverRuntime (Schedule)
open AuthNativeReceiver (ok kernel)
open AuthReceiverIdealEnd (initial initial_ok initial_eq)

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

omit [Wires W] [Fintype Ref] [DecidableEq Ref] in
private theorem receiver_original_host (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ W) (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) :
    ((((AuthenticatedIdealPrefix.core sid encS k).host W).handle (.inr ⟨.inl (.inr (.inr q)), e⟩)).run ((m, ot), g)) =
      (fun ((v, m'), ot', g') => (Sum.inr v, ((m', ot'), g'))) <$>
        receiverHost sid k e (ReceiverRuntime.step sid encS q m) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  have h :
      ((((Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1}).handle
        (.inr q)).run m) =
        (fun (r, m') => (Sum.inr r, m')) <$>
          ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {1}))
            (ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1}) (ReceiverRuntime.step sid encS q m)) := by
    change ProbOracleComp.simulate _ ((fun (r, m') => (Sum.inr r, m')) <$>
      ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1}) (ReceiverRuntime.step sid encS q m)) = _
    erw [ProbOracleComp.simulate_map]
  erw [h,ProbOracleComp.simulate_map]
  unfold receiverHost AuthenticatedForward.hostRuntime
  erw [ProbOracleComp.simulate_simulate (handler := Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {1}))]
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (h : B → C)
      (p : ProbOracleComp (ClosedPorts (W ⊕ AuthenticatedForward.StockReg P Sid)) A) :
      h <$> (f <$> p) = (fun x => h (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  have hm {A B : Type} (p : ProbOracleComp (ClosedPorts (W ⊕ AuthenticatedForward.StockReg P Sid)) A)
      (f h : A → B) (he : f = h) : f <$> p = h <$> p := by rw [he]
  refine hm _ _ _ ?_
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl

theorem receiver_original_eval (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : ReceiverRuntime.Schedule P) (e : Empty ↪ W) (m : ReceiverRuntime.Memory P)
    (ot : BatchState P) (g : Bank P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (AuthenticatedIdealPrefix.core sid encS k) W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      (((m,ot),g),zeroExtend z (ReceiverPhysicalTrigger.Size P Sid)) =
    (evalReceiver sid k e (ReceiverRuntime.step sid encS q m) ot g z).map
      (fun (((r,m'),ot',g'),z') => (Sum.inr r,((m',ot'),g'),z')) := by
  unfold QMachine.closedCall
  erw [receiver_original_host sid encS k q e m ot g, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl
omit [Wires W] [Fintype Ref] [DecidableEq Ref] in
theorem receiver_setup (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    ScopedSetupLaws (receiverStock sid encS d k) AuthNativeReceiver.repr sid {1} (ok sid) := by
  let adv := Quantum.GlobalPort.routeAccess (receiverCore sid encS d)
  refine ⟨?_,?_,(AuthReceiverIdealEnd.setup sid encS k).keepProgram⟩
  · intro c u g _
    have h := AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol sid) adv k {1} c u.1 g
    rw [← answer_lookup] at h
    exact h
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol sid) adv k {1} c w u.1 g

set_option maxHeartbeats 700000 in
theorem receiver_classical (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    ClassicalLaw (W := W) (Ref := Ref) (receiverStock sid encS d k) AuthNativeReceiver.repr
      (kernel sid encS) (ok sid) := by
  intro j e s g ρ hv
  -- Party inputs take a pure step. Evaluate the handler before lifting it
  -- to a closed call so the kernel never compares two complete hosts.
  rcases s with ⟨⟨m,ot⟩,T⟩
  rcases j with ⟨i,x⟩ | ⟨i,x⟩ | q
  · simp only [kernel, liftStep, idealStep, PMF.pure_map, placeState,
      AuthNativeReceiver.repr, AuthNativeReceiver.advance]
    apply ReceiverIdealExecution.closedParty
    rcases fin_two_cases i with rfl | rfl <;> rfl
  · simp only [kernel, liftStep, PMF.pure_map, placeState,
      AuthNativeReceiver.repr, AuthNativeReceiver.advance]
    apply ReceiverIdealExecution.closedParty
    rcases fin_two_cases i with rfl | rfl <;> rfl
  · have h := AuthNativeReceiver.law sid encS k (.inr (.inr q)) e ((m,ot),T) g ρ hv
    simp only [placeState, AuthNativeReceiver.repr] at h ⊢
    -- Compare the two evaluations at the same classical schedule. Keeping the
    -- oracle evaluations explicit avoids conversion between the two machines.
    erw [receiver_original_eval sid encS k q e m ot g ρ] at h
    erw [receiver_stock_eval d sid encS k q e m ot g ρ,
      receiver_live_schedule_eq d sid k e encS q m ot g ρ]
    exact h

set_option maxHeartbeats 700000 in
theorem receiver_stock_run {α : Type} (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (Y : ProbOracleComp (WidePorts P Sid W (LocalL P k) (LocalR P)) α)
    (hY : Y.QueriesSatisfy (permitted sid {1})) (z : DeviceState (Wires.card W) Ref Unit) :
    (receiverStock sid encS d k).run Y z = (AuthenticatedIdealPrefix.core sid encS k).run Y z := by
  let M := receiverStock sid encS d k
  let N := AuthenticatedIdealPrefix.core sid encS k
  -- Expand only initialization, leaving both controllers opaque.
  have hi : M.init.eval = (initial (Sid := Sid) encS).map AuthNativeReceiver.repr := by
    have h := initial_eq sid encS k
    erw [qgExecMachine_init] at h
    erw [qgExecMachine_init]
    exact h
  have hm := closed_native_run_scoped (t := sid) (C := {1}) M AuthNativeReceiver.repr
    (receiver_setup d sid encS k) (kernel sid encS) (receiver_classical d sid encS k)
    (AuthNativeReceiver.keep sid encS) (initial encS) hi (initial_ok sid encS) Y hY z
  have hn := closed_native_run_scoped (t := sid) (C := {1}) N AuthNativeReceiver.repr
    (AuthReceiverIdealEnd.setup sid encS k) (kernel sid encS) (AuthNativeReceiver.law sid encS k)
    (AuthNativeReceiver.keep sid encS) (initial encS) (initial_eq sid encS k) (initial_ok sid encS) Y hY z
  exact hm.trans hn.symm
end QromOT.BatchOT.Global.SimQPTExplicit
