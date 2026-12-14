module

public import QromOT.Security.OracleSimulation.ReceiverHost

/-! # Delaying the audited receiver simulator's opposite-tag coin in its native ideal world -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  QromOT.BatchOTq.Receiver.Glue QromOT.BatchOTq.Receiver.HiddenSpike QromOT.BatchOTq.Receiver.Hidden
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {R : RowsPart P}

/-- The eager simulator activation with the opposite-tag vector drawn only for the outgoing fourth flight. -/
noncomputable def delayedNet (q : NetQ P) (s : SimState P R) :
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × SimState P R) := by
  classical
  exact if revealsOpposite q s then do
    let o ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
    Prod.map id (setOpposite s.x.1) <$> simNet q (setOpposite (fun p => o p.2.2) s)
  else simNet q s

variable [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- The original dense tables and native ideal calls, with one small opposite-tag draw at reveal. -/
noncomputable def denseDelayed (encS : ProbComp P.EncCoins) : Simulator P Empty where
  State := SimState P (rowsPart P encS)
  init := (fun x => withTables encS x.1 x.2.1 x.2.2 (fun _ => 0)) <$> (simRt encS).init
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => delayedNet q

private theorem eager_action {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    ReceiverHost.action (W := W) (Ref := Ref) κ C (simR P (rowsPart P encS) κ) =
      ReceiverSchedule.schedule (ReceiverHost.external κ C) (ReceiverHost.dev κ C) := by
  funext q ⟨s,t⟩
  rcases q with i | ⟨q,e⟩ <;> rfl

private theorem delayed_action {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    ReceiverHost.action (W := W) (Ref := Ref) κ C (denseDelayed encS) =
      ReceiverSchedule.deferred (ReceiverHost.external κ C) (ReceiverHost.dev κ C) := by
  funext q ⟨s,t⟩
  rcases q with i | ⟨q,e⟩
  · rfl
  · by_cases hr : revealsOpposite q s
    · simp only [ReceiverHost.action, denseDelayed, StateT.run, delayedNet, ReceiverSchedule.deferred,
        hr, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_map, ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind,
        ReceiverSchedule.schedule, Function.comp_apply, PMF.map_comp]
      rfl
    · simp only [ReceiverHost.action, denseDelayed, StateT.run, delayedNet, ReceiverSchedule.deferred,
        hr, ↓reduceIte, ReceiverSchedule.schedule]

/-- All adaptive executions of the actual ideal functionality retain their output law when the
uniform opposite-tag table in the audited simulator is replaced by one fresh check vector. -/
theorem denseDelayed_run (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simR P (rowsPart P encS) κ) κ C) (idealWorld (denseDelayed encS) κ C) := by
  intro W Ref α _ _ _ Z d
  rw [ReceiverHost.run κ C _ (fun _ _ => rfl), ReceiverHost.run κ C _ (fun _ _ => rfl),
    simRt_initial encS κ, delayed_action, eager_action]
  congr 1
  funext f
  simp only [denseDelayed, ProbComp.eval_map, PMF.bind_map]
  erw [PMF.bind_bind]
  congr 1
  funext x
  let S := withTables encS x.1 x.2.1 x.2.2 (fun _ => 0)
  let t := (f, zeroExtend d (Wires.card (Empty ⊕ Empty)))
  let Y := ProbOracleComp.simulate (ReceiverHost.encode P W) Z
  have hh := congrArg (PMF.map Prod.fst) (ReceiverSchedule.deferred_run
    (ReceiverHost.external κ C) (ReceiverHost.dev κ C) Y S t)
  simp only [PMF.map_bind, ReceiverSchedule.observed, PMF.map_comp] at hh
  erw [PMF.bind_map]
  exact hh

end QromOT.BatchOTq.Compact.ReceiverCore
