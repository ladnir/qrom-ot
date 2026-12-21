import QromOT.Global.Authenticated.Sender.Basic

/-! Actual sender-controller routing through the authenticated ideal host. -/
noncomputable section
namespace QromOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender Compact AuthenticatedLayout
open AuthenticatedForward (SetupState StockReg)
open ReceiverRuntime (Schedule)
open Receiver.Sim (FQ)
open SessionRouting (Word)

variable {P : Params} {Sid : Type} [Session Sid]

theorem redirect_read (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.readNative s h x) = read s h x := by
  simp only [SenderRuntime.readNative, ReceiverBasisRead.readPublic, ReceiverBasisRead.readWord,
    read, ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, redirect]
  rfl

theorem redirect_callIdeal (s : Sid) (q : FQ P) :
    ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.callIdeal (Sid := Sid) q) =
      callIdeal s q := by
  rcases q with ⟨i,x⟩ | q
  · cases x <;>
      simp [SenderRuntime.callIdeal, SenderRuntime.callNet, callIdeal, emit, redirect] <;> rfl
  · simp [SenderRuntime.callIdeal, SenderRuntime.callNet, callIdeal, emit, redirect]
    rfl

theorem redirect_install (s : Sid) (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.install (Sid := Sid) (.sender f z K)) =
      install s (write f z K) := by
  simp only [SenderRuntime.install, SenderRuntime.callNet, install, map_eq_pure_bind,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
    redirect, batch, Programmable.Batch.role, OTEndpoint.principal, ite_true]
  apply bind_congr
  rintro (_ | _ | ok) <;> rfl

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

abbrev stock (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (AuthenticatedForward.boundProtocol (P := P) s)
    (Quantum.GlobalPort.routeAccess (core s keyS cfg)) k ({0} : Finset (Fin 2))

/-- Every activation of the actual controller uses the authenticated hosted
runtime, including responses, payloads, and the first flight. -/
theorem stock_host {V : Type} (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (k : ℕ) (q : Schedule P) (e : Empty ↪ V) (m : SenderRuntime.Memory P)
    (ot : BatchState P) (g : SetupState P Sid) :
    ((((stock s keyS cfg k).host V).handle (.inr ⟨.inl (.inr (.inr q)), e⟩)).run ((m, ot), g)) =
      (fun ((v, m'), ot', g') => (Sum.inr v, ((m', ot'), g'))) <$>
        host s k e (ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.step s cfg q m)) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  simp only [Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
    Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts,
    core, StateT.run]
  erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_simulate]
  unfold host
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (g : B → C)
      (p : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  let out := (belowSetup (P := P) (Sid := Sid) k e).runFrom
    ((belowProtocol s k).runFrom (ProbOracleComp.simulate (liftRuntime s)
      (ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.step s cfg q m))) ot) g
  apply congrArg (fun f : (((Option (FS.Message P) × SenderRuntime.Memory P) × BatchState P) ×
    SetupState P Sid) → AuthenticatedReceiver.Return P × ((SenderRuntime.Memory P × BatchState P) ×
      SetupState P Sid) => f <$> out)
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl


end QromOT.BatchOT.Global.AuthSender
