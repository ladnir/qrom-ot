import EchoOT.BatchOT.Global.ReceiverDenseHost

/-! # Arbitrary adaptive callers of the compact receiver simulator -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDenseRun
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FS FS.ReceiverExchange FixedTables
open ReceiverLocalPorts ReceiverDenseHost

variable {P : Params} {V Ref α : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Seed]

theorem audited_dense (encS : ProbComp P.EncCoins) (κ : ℕ)
    (Y : ProbOracleComp (ReceiverWide.Target P V) α) (ρ : DeviceState (Wires.card V) Ref Unit) :
    ((ReceiverIdealExchange.withAdapter (P := P)).comp (Sim.Wid P (Glue.rowsPart P encS) κ)).run Y ρ =
      (dense encS κ).run Y ρ := by
  unfold dense
  rw [QMachine.run_comp,QMachine.run_comp]
  exact ReceiverCore.denseDelayed_run encS κ {1} _ _

abbrev ScheduleMatch (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P) :=
  ∀ (q : ReceiverFSContext.ClassicalQuery P) (e : FS.lend P q.native ↪ V)
    (s : ReceiverReduced.QState (ReceiverIdeal.Data P) V Ref),
    ReceiverCore.valid s.1.1.core →
    (ReceiverReduced.act encS T (.inr ⟨.inr (.inr q.native),e⟩) s).map (Prod.map id (joint encS T)) =
      QMachine.closedCall (dense encS κ) V Ref (.inr ⟨.inr (.inr q.native),e⟩) (joint encS T s)

theorem fixed_run (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P)
    (sched : ScheduleMatch (V := V) (Ref := Ref) encS κ T)
    (Y : ProbOracleComp (ReceiverWide.Target P V) α)
    (s : ReceiverReduced.QState (ReceiverIdeal.Data P) V Ref) (hs : ReceiverCore.valid s.1.1.core) :
    (ProbOracleComp.runWith (ReceiverReduced.act encS T) Y s).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall (dense encS κ) V Ref) Y
        (joint encS T s)).map Prod.fst := by
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ (joint encS T)
    (fun x => ReceiverCore.valid x.1.1.core) _ _ Y s hs
  · intro q x hx r x' h
    exact ReceiverReduced.preserves encS T q x hx (r,x') h
  · rintro (op | ⟨⟨i,x⟩ | p | q,e⟩) u hu
    · exact device encS κ T op u
    · exact party encS κ T i x e u
    · exact rejected encS κ T p e u
    · cases q with
      | deliver i => exact sched (.deliver i) e u hu
      | read i => exact sched (.read i) e u hu
      | inject i m => exact sched (.inject i m) e u hu
      | main => exact hash encS κ T .main e u
      | bind => exact hash encS κ T .bind e u
      | first => exact hash encS κ T .first e u
      | challenge => exact hash encS κ T .challenge e u

theorem init_start (encS : ProbComp P.EncCoins) (κ : ℕ) (k : St encS → PMF α) :
    (dense encS κ).init.eval.bind k =
      (ReceiverSessionLaw.single P).bind fun T => (ReceiverCore.controller encS).init.eval.bind fun m =>
        k (represent encS T (ReceiverIdealExecution.startMemory m,{})) := by
  rw [dense_init]
  apply congrArg (PMF.bind _)
  funext T
  simp only [ReceiverIdealExecution.startMemory,ReceiverCore.controller,ProbComp.eval_bind,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind]

theorem run (encS : ProbComp P.EncCoins) (κ : ℕ)
    (sched : ∀ T, ScheduleMatch (V := V) (Ref := Ref) encS κ T)
    (Y : ProbOracleComp (ReceiverWide.Target P V) α) (ρ : DeviceState (Wires.card V) Ref Unit) :
    ((ReceiverIdealExchange.withAdapter (P := P)).comp (Sim.Wid P (Glue.rowsPart P encS) κ)).run Y ρ =
      (ReceiverSessionLaw.single P).bind fun T => (ReceiverCore.controller encS).init.eval.bind fun m =>
        (ProbOracleComp.runWith (ReceiverReduced.act encS T) Y
          ((ReceiverIdealExecution.startMemory m,{}),ρ)).map Prod.fst := by
  rw [audited_dense,QMachine.run_eq_closedCall]
  erw [init_start]
  apply congrArg (PMF.bind _)
  funext T
  apply congrArg (PMF.bind _)
  funext m
  exact (fixed_run encS κ T (sched T) Y ((ReceiverIdealExecution.startMemory m,{}),ρ)
    (show ReceiverCore.valid _ from rfl)).symm

end EchoOT.BatchOT.Global.ReceiverDenseRun
