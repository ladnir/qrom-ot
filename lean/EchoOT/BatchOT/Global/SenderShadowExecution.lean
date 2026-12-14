import EchoOT.BatchOT.Global.SenderShadowTrace

/-! # Eager sender shadow as a full wide-query simulation under local fixed tables -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderShadowExecution
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender SenderShadowTrace
open SenderRuntime SenderActivations SenderIdealHost SenderSchedule
open SenderRuntimeHybrid (Draw keys StockReg StockState core stop)
open SenderSchedulePhysical (pre post current)
open SenderShadowHost (Stock lift gate overlayGate machine)
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem conditioned {α : Type} (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (init : ProbComp (Stock P Sid)) (d : Draw P Sid) (n : FirstNonce P)
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) (x : Data P W Ref) (hx : valid d n x) :
    (ProbOracleComp.runWith (QMachine.closedCall (machine sid keyS cfg κ init) W Ref) Y
      (host sid d n x)).map Prod.fst =
    (ProbOracleComp.runWith (SenderWideLaw.call (post sid d n).tables cfg) Y
      (localState ((post sid d n).tables sid) x)).map Prod.fst := by
  exact (ProbOracleComp.runWith_map_fst_of_invariant (mid sid d n cfg) _ (host sid d n) (valid d n)
    (keep sid d n cfg) (toHost sid keyS cfg κ init d n) Y x hx).symm.trans
    (ProbOracleComp.runWith_map_fst_of_invariant _ _ (localState ((post sid d n).tables sid))
      (valid d n) (keep sid d n cfg) (fun q s _ => toLocal sid d n cfg q s) Y x hx)

/-- The actual eager-shadow game, for all adaptively scheduled environment
calls and any initial quantum state. The target and public bank are coupled
to the native ideal simulator even on a schedule with no first flight. -/
theorem shadow_eq (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (Z : SenderRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    SenderRuntimeHybrid.shadowGame sid keyS cfg Z κ z =
      (independentTables P Sid).eval.bind fun base => (FS.SenderSim.init keyS).eval.bind fun s =>
        (ProbOracleComp.runWith (SenderWideLaw.call (Function.update base sid (SenderSetupLaw.tables s)) cfg)
          (Z κ z) ((s,{}),Z.init κ z)).map Prod.fst := by
  let witness := fun (bank : Sid → FixedTables.Tables P) (s : FS.SenderSim.Private P) =>
    (ProbOracleComp.runWith (SenderWideLaw.call bank cfg) (Z κ z) ((s,{}),Z.init κ z)).map Prod.fst
  rw [← SenderSetupLaw.joint sid keyS witness]
  unfold SenderRuntimeHybrid.shadowGame
  rw [QMachine.run_eq_closedCall]
  dsimp only [ReceiverActivation.machine]
  simp only [ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,PMF.bind_bind,PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext d
  apply congrArg (PMF.bind _)
  funext n
  let x : Data P (Z.Reg κ) Unit := (({n,k := d.k},{}),Z.init κ z)
  have h := conditioned sid keyS cfg κ (pure (lift sid d n x.1.1 x.1.2)) d n (Z κ z) x ⟨rfl,rfl⟩
  have target : (post sid d n).tables sid = SenderSetupLaw.tables (SenderSetupLaw.attach (d.bank sid) n d.k) := by
    unfold post pre
    rw [SenderSetupLaw.installed,Function.update_self]
  dsimp only [localState] at h
  rw [target] at h
  exact h

end EchoOT.BatchOT.Global.SenderShadowExecution
