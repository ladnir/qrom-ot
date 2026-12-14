import EchoOT.BatchOT.Global.ReceiverRuntime
import EchoOT.BatchOT.Global.WriteExecution

/-! # Prefix activations of the stock global receiver execution -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverRuntimeStock

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout ReceiverRuntime

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

abbrev StockReg (P : Params) (Sid : Type) [Session Sid] := (ReceiverRuntime.Reg P Sid ⊕ Empty) ⊕ Empty
abbrev StockState (P : Params) (Sid : Type) := (ReceiverRuntime.Memory P × BatchState P) × State P Sid

abbrev stock (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :=
  qgExecMachine (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
    (SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (ReceiverRuntime.simulator sid encS)) κ ({1} : Finset (Fin 2))

/-- The actual stock initialization samples the common table families independently
of the native receiver core's private memory. -/
theorem stock_init_eval (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    (stock sid encS κ).init.eval = (independentTables P Sid).eval.bind fun T =>
      (ReceiverCore.controller encS).init.eval.map
        (fun core => ((⟨core,none⟩, ({} : BatchState P)), ({tables := T} : State P Sid))) := by
  erw [qgExecMachine_init]
  let coreInit : ProbComp (ReceiverCore.Memory P) := (ReceiverCore.controller encS).init
  change ((do
      let T ← (fun t => ({tables := t} : State P Sid)) <$> independentTables P Sid
      let ot ← pure ({} : BatchState P)
      let mem ← (fun core => (⟨core,none⟩ : ReceiverRuntime.Memory P)) <$> coreInit
      pure ((mem,ot), T)) : ProbComp (StockState P Sid)).eval = _
  simp only [ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_map,PMF.pure_bind,PMF.bind_bind,
    PMF.map,Function.comp_def]
  rfl

/-- An equivalent initialization law with the initial waiting phase explicit on
all values in the type of private draws. -/
theorem stock_init_eval_wait (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    (stock sid encS κ).init.eval = (independentTables P Sid).eval.bind fun T =>
      (ReceiverCore.controller encS).init.eval.map (fun core =>
        ((⟨{core with phase := .wait1},none⟩, ({} : BatchState P)), ({tables := T} : State P Sid))) := by
  rw [stock_init_eval]
  apply congrArg (PMF.bind _)
  funext T
  simp only [ReceiverCore.controller, ProbComp.eval_bind,ProbComp.eval_pure,PMF.map,
    PMF.bind_bind,PMF.pure_bind]
  rfl

/-- Direct public setup calls touch only the caller's lent quantum register. -/
theorem stock_public (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (s : StockState P Sid) :
    (((stock sid encS κ).handle (.inr (.inl .eval))).run s) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) s.2))
      pure ((),s)) := by
  rcases s with ⟨⟨mem,ot⟩,g⟩
  rfl

/-- Ordinary party activations retain the router's honest/corrupt distinction. -/
theorem stock_party (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : StockState P Sid) :
    (((stock sid encS κ).handle (.inl (.inl (i,x)))).run s) =
      if i ∈ ({1} : Finset (Fin 2)) then pure (none,s)
      else let y := inputStep i x s.1.2
           pure (y.1,((s.1.1,y.2),s.2)) := by
  rcases s with ⟨⟨mem,ot⟩,g⟩
  rcases fin_two_cases i with rfl|rfl <;> rfl

/-- Before a key trigger, the actual stock simulator's step is the native
salt-blind scheduling step and leaves the setup and OT state unchanged. -/
theorem stock_adv_quiet (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (q : Schedule P) (s : StockState P Sid) (phase : s.1.1.core.phase = .wait1)
    (quiet : triggerKeys q s.1.1 = none) :
    (((stock sid encS κ).handle (.inl (.inr q))).run s) =
      let y := quietStep q s.1.1
      pure (y.1,((y.2,s.1.2),s.2)) := by
  rcases s with ⟨⟨mem,ot⟩,g⟩
  unfold stock qgExecMachine
  erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below]
  erw [QMachine.gLiftAdversary_handle_adv]
  have h :
      (((SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid)
        (ControlSpec := ControlSpec P Sid) (ReceiverRuntime.simulator sid encS)) κ {1}).handle q).run mem =
        pure (quietStep q mem) := by
    change ProbOracleComp.simulate _ (step sid encS q mem) = _
    erw [step_quiet sid encS q mem phase quiet]
    rfl
  erw [h]
  rfl

end EchoOT.BatchOT.Global.ReceiverRuntimeStock
