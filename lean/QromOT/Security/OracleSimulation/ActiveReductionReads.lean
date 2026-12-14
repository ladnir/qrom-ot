module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.OracleSimulation.ActiveReductionState

/-! # Reads by the active reduction inside the native lattice challenge world -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender
  Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} [Nonempty P.Table]

noncomputable abbrev world (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) :=
  (Parallel.keepRight (tripleTables P) (fun _ : KeyQ => Empty) (KeySpec P)).comp ((keyWorld P law) κ)

variable (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)
  {L V : Type} (e : (Empty ⊕ (Empty ⊕ Empty ⊕ Empty) ⊕ Empty) ⊕ L ↪ V)

noncomputable abbrev below := (world law κ).below Empty e

noncomputable abbrev routeBelow (c : Coins P) (s : Warm P) : Machine (ClosedPorts V) (ROPorts P (Empty ⊕ L)) where
  State := (world law κ).State
  init := (world law κ).init
  handle q t := (below law κ e).runFrom
    (ProbOracleComp.simulate (liftImports (fun _ : KeyQ => Empty) (KeySpec P)) (routeCall c s q)) t

theorem run_routed {α : Type} (c : Coins P) (s : Warm P) (p : ProbOracleComp (ROPorts P (Empty ⊕ L)) α)
    (t : (world law κ).State) :
    (below law κ e).runFrom (routed c s p) t = (routeBelow law κ e c s).runFrom p t := by
  unfold routed
  rw [ProbOracleComp.simulate_simulate]
  have h := Machine.runFrom_simulate_left (below law κ e) (routeBelow law κ e c s) id
    (fun q => ProbOracleComp.simulate (liftImports (fun _ : KeyQ => Empty) (KeySpec P)) (routeCall c s q))
    (fun q => ProbOracleComp.query q) (fun q t => by
      rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      rfl) p t
  simpa only [ProbOracleComp.simulate_query_self, Prod.map_id, id_map, id_eq] using h

def effective (c : Coins P) (s : Warm P) (T v : P.Table) : P.Table :=
  fun x => if s.slice c x then v x else (activeWrite c.n c.b c.k s.ch x).getD (T x)

/-- The challenge is retained, all three oracle states are retained, and the receiver reads
the programmed or refreshed entry selected by its current phase. -/
theorem routeAnswers (c : Coins P) (s : Warm P) (T v : P.Table) (Hb : P.BindTable)
    (ch : Lattice.Challenge P) : AnswersReads (routeBelow law κ e c s) (effective c s T v)
      Hb ((T,v,Hb),ch) := by
  constructor
  · intro x wires
    change (below law κ e).runFrom (ProbOracleComp.simulate _
      (Prod.fst <$> ProbOracleComp.simulate _ (((refreshProtocol (s.slice c)
        (activeWrite c.n c.b c.k s.ch)).handle (.mainRead x)).run ()))) ((T,v,Hb),ch) = _
    cases h : s.slice c x <;> cases hw : activeWrite c.n c.b c.k s.ch x <;>
      simp only [refreshProtocol, effective, h, hw] <;> rfl
  · intro p wires
    rfl

theorem run_receiver (c : Coins P) (s : Warm P) (m : Flight P)
    (T v : P.Table) (Hb : P.BindTable) (ch : Lattice.Challenge P) :
    (below law κ e).runFrom (routed c s (receiverOnQ s.recv m)) ((T,v,Hb),ch) =
      pure (receiverOn (effective c s T v) Hb s.recv m, ((T,v,Hb),ch)) := by
  rw [run_routed]
  exact runFrom_receiverOnQ (routeAnswers law κ e c s T v Hb ch) s.recv m

end QromOT.BatchOTq.Compact.ActiveReduction
