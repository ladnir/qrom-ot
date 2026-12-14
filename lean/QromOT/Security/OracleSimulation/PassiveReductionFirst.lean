module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.OracleSimulation.PassiveReductionState

/-! # First activation under a fixed key challenge and pair of tables -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.PassiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive QromOT.BatchOTq
  QromOT.BatchOTq.Sender QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} [Nonempty P.Table]

noncomputable abbrev world (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) :=
  (Parallel.keepRight (Parallel.pair (tableMain P) (tableBind P))
    (fun _ : KeyQ => Empty) (KeySpec P)).comp ((keyWorld P law) κ)

variable (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)
  {L V : Type} (e : (Empty ⊕ (Empty ⊕ Empty) ⊕ Empty) ⊕ L ↪ V)

noncomputable abbrev below := (world law κ).below Empty e

/-- One regular oracle call interpreted by the reduction at the current write. -/
noncomputable abbrev patchBelow (w : Writes P) : Machine (ClosedPorts V) (ROPorts P (Empty ⊕ L)) where
  State := (world law κ).State
  init := (world law κ).init
  handle q s := (below law κ e).runFrom
    (ProbOracleComp.simulate (liftImports (fun _ : KeyQ => Empty) (KeySpec P)) (patchCall w q)) s

theorem run_patched {α : Type} (w : Writes P) (p : ProbOracleComp (ROPorts P (Empty ⊕ L)) α)
    (s : (world law κ).State) :
    (below law κ e).runFrom (patched w p) s = (patchBelow law κ e w).runFrom p s := by
  unfold patched
  rw [ProbOracleComp.simulate_simulate]
  have h := Machine.runFrom_simulate_left (below law κ e) (patchBelow law κ e w) id
    (fun q => ProbOracleComp.simulate (liftImports (fun _ : KeyQ => Empty) (KeySpec P)) (patchCall w q))
    (fun q => ProbOracleComp.query q) (fun q s => by
      rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      rfl) p s
  simpa only [ProbOracleComp.simulate_query_self, Prod.map_id, id_map, id_eq] using h

/-- Reading through the actual reduction yields the effective table and the original packet hash. -/
theorem patchAnswers (w : Writes P) (T : P.Table) (Hb : P.BindTable) (ch : Lattice.Challenge P) :
    AnswersReads (patchBelow law κ e w) (fun x => (w.main x).getD (T x)) Hb ((T, Hb), ch) := by
  constructor
  · intro a wires
    change (below law κ e).runFrom (ProbOracleComp.simulate _
      (Prod.fst <$> ProbOracleComp.simulate _ (((patchProtocol w.main (fun _ => none)).handle
        (.mainRead a)).run ()))) ((T,Hb),ch) = _
    cases h : w.main a <;> simp only [patchProtocol, h] <;> rfl
  · intro p wires
    rfl

def readyValue (H : RowHiding P) (T : P.Table) (Hb : P.BindTable) (ch : Lattice.Challenge P) :
    State H → Writes P × Warm P
  | .inl c => (⟨c.n, c.b, c.K, ch⟩, Warm.erase (Passive.Key.build H (c.attach T Hb) ch))
  | .inr t => t

/-- The key query and subsequent finite reads do not change the original tables or the challenge. -/
theorem run_ready (H : RowHiding P) (T : P.Table) (Hb : P.BindTable) (ch : Lattice.Challenge P)
    (s : State H) :
    (below law κ e).runFrom (ready H s) ((T,Hb),ch) =
      pure (readyValue H T Hb ch s, ((T,Hb),ch)) := by
  cases s with
  | inr t => rfl
  | inl c =>
    let w : Writes P := ⟨c.n, c.b, c.K, ch⟩
    let d := c.attach T Hb
    let M := patchBelow law κ e w
    have ht : (Passive.Key.buildD d ch).table (PCfg.h2 P) = fun x => (w.main x).getD (T x) :=
      passiveBuild_table H d ch
    have ha : AnswersReads M ((Passive.Key.buildD d ch).table (PCfg.h2 P)) d.Hb ((T,Hb),ch) := by
      rw [ht]
      exact patchAnswers law κ e w T Hb ch
    have hh := runFrom_readKeyView (M := M) H d ch dfltTable ((T,Hb),ch) ha
    let f (x : PSt P × M.State) := ((w, Warm.erase x.1), x.2)
    have hv := congrArg (fun z => f <$> z) hh
    simp only [Functor.map_map, map_pure] at hv
    unfold ready
    erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.below_handle_inr]
    change (below law κ e).runFrom
      (patched w (readKeyView dfltTable H c.n c.b c.sc c.ρ c.ab c.tl) >>= fun v =>
        pure (w, Warm.start v)) ((T,Hb),ch) = _
    erw [Machine.runFrom_bind, run_patched]
    simp only [Machine.runFrom_pure, bind_pure_comp]
    exact hv

end QromOT.BatchOTq.Compact.PassiveReduction
