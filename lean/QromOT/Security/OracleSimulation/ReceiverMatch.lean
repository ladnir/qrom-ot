module

public import QromOT.Security.OracleSimulation.ReceiverClassical
public import QromOT.Security.OracleSimulation.ReceiverPlaced
public import CslibFrontier.Probability.PMF.Bind

/-! # The compressed corrupt-receiver simulator in the native ideal execution -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  QromOT.BatchOTq.Receiver.Glue Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

private theorem table_host_run {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2))
    (Y : ProbOracleComp (ReceiverSchedule.Calls (ReceiverHost.Input P W) (ReceiverHost.Label P W)) α)
    (s : (simRt encS).State) (t : ReceiverHost.State P W Ref) (hs : valid s.1) :
    (ProbOracleComp.runWith (ReceiverHost.action κ C (simRtEmpty encS)) Y (s,t)).map Prod.fst =
      (ProbOracleComp.runWith (ReceiverHost.action κ C (denseDelayed encS)) Y (inlineState encS s,t)).map
        Prod.fst := by
  let rep := fun (st : (simRt encS).State × ReceiverHost.State P W Ref) => (inlineState encS st.1,st.2)
  apply ProbOracleComp.runWith_map_fst_of_invariant (ReceiverHost.action κ C (simRtEmpty encS))
    (ReceiverHost.action κ C (denseDelayed encS)) rep (fun st => valid st.1.1) _ _ Y (s,t) hs
  · rintro (i | ⟨q,e⟩) ⟨s,t⟩ hs a ⟨s',t'⟩ hx
    · obtain ⟨⟨_,_⟩,_, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      cases eq
      exact hs
    · obtain ⟨⟨⟨_,_⟩,_⟩,hy,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      cases eq
      exact simRtEmpty_valid encS (.inr q) s hs (ReceiverHost.dev κ C q e) t _ hy
  · rintro (i | ⟨q,e⟩) ⟨s,t⟩ hs
    · simp only [ReceiverHost.action, rep, PMF.map_comp]
      rfl
    · by_cases h : ∃ g, q = .ro g
      · obtain ⟨g,rfl⟩ := h
        exact placed_ro encS κ C g e s t
      · exact placed_message encS κ C q (fun g eq => h ⟨g,eq⟩) e s t hs

/-- On the native ideal functionality the table controller and delayed receiver simulator
have identical output laws for every caller, reference state and corruption set. -/
theorem simRt_delayed_run (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simRt encS) κ C) (idealWorld (denseDelayed encS) κ C) := by
  intro W Ref α _ _ _ Z d
  refine (simRtEmpty_run encS κ C Z d).symm.trans ?_
  rw [ReceiverHost.run κ C _ (fun _ _ => rfl), ReceiverHost.run κ C _ (fun _ _ => rfl)]
  congr 1
  funext f
  change (simRt encS).init.eval.bind _ =
    (((fun s => inlineState encS s) <$> (simRt encS).init).eval.bind _)
  erw [ProbComp.eval_map, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun s hs =>
    table_host_run encS κ C _ s _ (simRt_init_valid encS hs)

/-- Exact native ideal-world substitution of the compressed receiver controller for the
audited receiver simulator with the concrete row packet and its original independent coins. -/
theorem simRc_run (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simRc encS) κ C) (idealWorld (simR P (rowsPart P encS) κ) κ C) := by
  intro W Ref α _ _ _ Z d
  exact (simRc_table_run encS κ C Z d).trans <|
    (simRt_delayed_run encS κ C Z d).trans (denseDelayed_run encS κ C Z d).symm

end QromOT.BatchOTq.Compact.ReceiverCore
