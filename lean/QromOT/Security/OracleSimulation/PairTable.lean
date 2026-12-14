module

public import QromOT.Security.OracleSimulation.Pair

/-! # Inlining the table oracles of the both-corrupt simulator -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params) [Nonempty P.Table]

private def inlineSlots (s : (Slots P × P.Table × P.BindTable) × BatchState P) :
    BSt P × BatchState P := (⟨s.1.2.1, s.1.2.2, s.1.1.sout, s.1.1.rout⟩, s.2)

/-- In the both-corrupt world the paired table oracles give the same law as the simulator's
two private tables, for every environment and joint initial state. -/
theorem simBt_run (κ : ℕ) :
    RunEq (idealWorld (simBt P) κ Finset.univ) (WidB P κ) := by
  apply runEq_of_place (Equiv.equivOfIsEmpty _ _) (inlineSlots P)
  · change (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
        (simB P).init >>= fun s => pure (s, sF)) : ProbComp _).eval = _
    change _ = (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
      (simBt P).init >>= fun s => pure (s, sF)) : ProbComp _).eval.map (inlineSlots P)
    simp only [simB, simBt, simPair, tableMain,
      tableBind, Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.TableRO, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, inlineSlots]
  · intro q s
    obtain ⟨⟨slots, tables⟩, sF⟩ := s
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q with
      | deliver i => rfl
      | read i => rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | ro c =>
        cases c with
        | mainQuery =>
          change (ProbOracleComp.query (spec := ClosedPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)))
            (.inl ⟨_, Function.Embedding.inr,
            .unitary (xorGate (typedTableAnswer (mainEnc P)
              (Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.routedAddr (decode P.Addr)
                (fun _ => false)) tables.1))⟩) >>=
            fun _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
              inlineSlots P ((slots, tables), sF))) = _
          rw [main_gate_eq P]
          rfl
        | bindQuery =>
          change (ProbOracleComp.query (spec := ClosedPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)))
            (.inl ⟨_, Function.Embedding.inr,
            .unitary (xorGate (typedTableAnswer (bindEnc P)
              (Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle.routedAddr (decode P.Packet)
                (fun _ => false)) tables.2))⟩) >>=
            fun _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
              inlineSlots P ((slots, tables), sF))) = _
          rw [bind_gate_eq P]
          rfl

end QromOT.BatchOTq.Compact
