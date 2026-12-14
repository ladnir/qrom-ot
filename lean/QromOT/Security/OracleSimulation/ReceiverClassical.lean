module

public import QromOT.Security.OracleSimulation.ReceiverRebase
public import QromOT.Security.OracleSimulation.ReceiverMessages

/-! # Classical activations on the common private register -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  QromOT.BatchOTq.Receiver.Glue Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- The actual table implementation and delayed receiver have the same open oracle program
on classical network operations after identifying their states and empty registers. -/
theorem empty_messages (encS : ProbComp P.EncCoins) (q : NetQ P) (hq : ∀ g, q ≠ .ro g)
    (s : (simRt encS).State) (hv : valid s.1) :
    Prod.map id (inlineState encS) <$> ((simRtEmpty encS).handle (.inr q)).run s =
      ((denseDelayed encS).handle (.inr q)).run (inlineState encS s) := by
  rcases s with ⟨m,T,Hb⟩
  have hh := tables_net_msgs q hq (Function.Embedding.refl _) encS m T Hb (fun _ => 0) hv
  have he := congrArg (ProbOracleComp.simulate (wireMap (emptyTableWires (LN P q)))) hh
  dsimp only at he
  erw [ProbOracleComp.simulate_map, wireMap_msgNet] at he
  change Prod.map id _ <$> ProbOracleComp.simulate (wireMap (emptyTableWires (LN P q)))
    ((((controller encS).comp (tables P)).handle (.inr q)).run (m,T,Hb)) =
    delayedNet q (inlineState encS (m,T,Hb))
  erw [QMachine.comp_handle_run_below, ProbOracleComp.simulate_map, Functor.map_map,
    delayedNet_msgs q _ hq]
  exact he

/-- The native host's classical receiver steps preserve the full external state jointly with
the reply and the represented simulator state. -/
theorem placed_message {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) (q : NetQ P) (hq : ∀ g, q ≠ .ro g)
    (e : ReceiverHost.Label P W q) (s : (simRt encS).State) (t : ReceiverHost.State P W Ref)
    (hv : valid s.1) :
    (ReceiverHost.action κ C (simRtEmpty encS) (.inr ⟨q,e⟩) (s,t)).map
      (fun (a,s',t') => (a,inlineState encS s',t')) =
      ReceiverHost.action κ C (denseDelayed encS) (.inr ⟨q,e⟩) (inlineState encS s,t) := by
  have hh := congrArg (fun p => ProbOracleComp.runWith (ReceiverHost.dev κ C q e) p t)
    (empty_messages encS q hq s hv)
  erw [ProbOracleComp.runWith_map] at hh
  simp only [ReceiverHost.action]
  erw [← hh, PMF.map_comp, PMF.map_comp]
  rfl

end QromOT.BatchOTq.Compact.ReceiverCore
