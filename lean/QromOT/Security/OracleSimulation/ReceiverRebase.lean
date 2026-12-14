module

public import QromOT.Security.OracleSimulation.ReceiverDelayed
public import QromOT.Security.OracleSimulation.ReceiverInvariant
public import QromOT.Security.OracleSimulation.PassiveWorld

/-! # Placing the table receiver and audited receiver on the same empty private register -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  QromOT.BatchOTq.Receiver.Glue Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- Remove the empty private registers of the two table machines without changing lent wires. -/
def emptyTableWires (L : Type) : (Empty ⊕ (Empty ⊕ Empty)) ⊕ L ↪ Empty ⊕ L :=
  (Equiv.sumCongr (Equiv.equivOfIsEmpty _ _) (Equiv.refl L)).toEmbedding

noncomputable def simRtEmpty (encS : ProbComp P.EncCoins) : Simulator P Empty where
  State := (simRt encS).State
  init := (simRt encS).init
  handle q s := ProbOracleComp.simulate (wireMap (emptyTableWires _)) (((simRt encS).handle q).run s)

/-- Interpret the table implementation in the delayed simulator's dense mathematical state. -/
def inlineState (encS : ProbComp P.EncCoins) (s : (simRt encS).State) :=
  withTables encS s.1 s.2.1 s.2.2 (fun _ => 0)

theorem simRtEmpty_run (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simRtEmpty encS) κ C) (idealWorld (simRt encS) κ C) := by
  refine idealWorld_map (P := P) (Equiv.equivOfIsEmpty (Empty ⊕ (Empty ⊕ Empty)) Empty)
    (simRt encS) (simRtEmpty encS) id ?_ ?_ κ C
  · exact (PMF.map_id _).symm
  · intro q s
    change id <$> _ = _
    exact id_map _

theorem simRtEmpty_valid (encS : ProbComp P.EncCoins) :
    (simRtEmpty encS).Preserves (fun s => valid s.1) := by
  intro q s hs τ oracle t x hx
  change x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.simulate _ _) t).support at hx
  erw [ProbOracleComp.runWith_simulate] at hx
  exact simRt_valid encS q s hs _ t x hx

end QromOT.BatchOTq.Compact.ReceiverCore
