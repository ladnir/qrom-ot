module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Projecting the final classical state of a closed quantum machine

Transport equality of handlers through the hosted execution. Keeping the projected state
lets the sender apply the late-disagreement bound to a flag in the final bookkeeping.
-/

public section

namespace QromOT.BatchOTq.Sender.Bridge

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {O ιE WZ α Ref : Type} {LE E : ιE → Type}
  [Wires WZ] [Wires O] [Fintype Ref] [DecidableEq Ref]

/-- Projecting every activation also projects the joint law of caller output and final state. -/
theorem runState_project
    (M N : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (f : M.State → N.State)
    (hinit : N.init.eval = M.init.eval.map f)
    (hstep : ∀ q s, (Prod.map id f) <$> (M.handle q).run s = (N.handle q).run (f s))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState Z ρ).map (Prod.map id f) = N.runState Z ρ := by
  have proj (s : M.State) :
      (N.host WZ).runFrom Z (f s) = Prod.map id f <$> (M.host WZ).runFrom Z s := by
    have h := Machine.runFrom_simulate_self (N.host WZ) (M.host WZ) f
      (fun i => ProbOracleComp.query i) (fun q b => ?_) Z s
    · rwa [ProbOracleComp.simulate_query_self] at h
    · rw [ProbOracleComp.simulate_query_self]
      rcases q with op | ⟨p, e⟩
      · rfl
      · change ProbOracleComp.simulate (wireMap (resolve e)) ((N.handle p).run (f b)) =
          Prod.map id f <$> ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle p).run b)
        rw [← hstep, ProbOracleComp.simulate_map]
  rw [QMachine.runState, QMachine.runState, ProbOracleComp.runWith_sample_bind,
    ProbOracleComp.runWith_sample_bind, hinit, PMF.bind_map, PMF.map_bind, PMF.map_bind,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [Function.comp_apply, proj, ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
  rfl

end QromOT.BatchOTq.Sender.Bridge
