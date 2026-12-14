module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.OracleSimulation.PassiveController

/-! # Inlining the passive controller's table backend -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FQ FLend FSpec)

variable {P : Params} [Nonempty P.Table]

/-- Reconstruct the audited state before or after the first activation. -/
def inlinePassive (H : RowHiding P) (s : (PassiveCoins H ⊕ PassiveSt P) × RO.State P) :
    SimSt P :=
  match s.1 with
  | .inl c => SimSt.start (viewOf H s.2.1 s.2.2 c.n c.ρ c.ab c.sc c.tl c.W)
  | .inr t => t.attach s.2.1 s.2.2

/-- The oracle under one controller activation, placing its wires at `e`. -/
noncomputable abbrev passiveBelow (P : Params) [Nonempty P.Table] {L V : Type} (e : (Empty ⊕ Empty) ⊕ L ↪ V) :=
  (Parallel.keepRight (ro P) (FLend P) (FSpec P)).below Empty e

/-- The oracle handles the reads in an initialization program exactly as the original pair of
tables, while functionality calls stay available on the other import. -/
theorem below_reads {L V β : Type} (e : (Empty ⊕ Empty) ⊕ L ↪ V)
    (p : ProbOracleComp (ROPorts P (Empty ⊕ L)) β) (t : RO.State P) :
    (passiveBelow P e).runFrom (ProbOracleComp.simulate (liftImports (FLend P) (FSpec P)) p) t =
      ProbOracleComp.simulate (deviceAt (L := FLend P) (E := FSpec P) (Function.Embedding.refl V))
        (((ro P).below Empty e).runFrom p t) := by
  refine (Machine.runFrom_simulate_left (passiveBelow P e) ((ro P).below Empty e) id
    (liftImports (FLend P) (FSpec P)) (deviceAt (Function.Embedding.refl V))
    (fun q s => ?_) p t).trans ?_
  · rcases q with op | ⟨q, wires⟩
    · cases op with
      | mk k w a => cases a <;> rfl
    · cases q <;> rfl
  · change id <$> _ = _
    exact id_map _

/-- Forwarding functionality calls through the table backend preserves its state. -/
theorem below_func {L V β : Type} (e : (Empty ⊕ Empty) ⊕ L ↪ V)
    (p : ProbOracleComp (QPorts (Empty ⊕ L) (FLend P) (FSpec P)) β) (t : RO.State P) :
    (passiveBelow P e).runFrom (ProbOracleComp.simulate passF p) t =
      (fun x => (x, t)) <$>
        ProbOracleComp.simulate (wireMap (compWires.trans e)) p := by
  induction p using ProbOracleComp.induction with
  | pure v => rfl
  | sample_bind n k ih =>
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, map_bind]
    exact congrArg _ (funext ih)
  | query_bind q k ih =>
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, map_bind]
    have h : (passiveBelow P e).runFrom (passF q) t =
        (fun r => (r, t)) <$> wireMap (compWires.trans e) q := by
      rcases q with op | ⟨g, w⟩
      · cases op with
        | mk k w a => cases a <;> rfl
      · rfl
    erw [h, bind_map_left]
    exact congrArg _ (funext ih)

/-- The pure classical state represented by the coins or by a warm transcript. -/
def readyValue (H : RowHiding P) (t : RO.State P) :
    PassiveCoins H ⊕ PassiveSt P → PassiveSt P
  | .inl c => PassiveSt.erase (SimSt.start (viewOf H t.1 t.2 c.n c.ρ c.ab c.sc c.tl c.W))
  | .inr s => s

/-- A first or subsequent initialization under the table backend is deterministic. -/
theorem below_ready {L V : Type} (e : (Empty ⊕ Empty) ⊕ L ↪ V) (H : RowHiding P)
    (u : PassiveCoins H ⊕ PassiveSt P) (t : RO.State P) :
    (passiveBelow P e).runFrom (passiveReady H u) t = pure (readyValue H t u, t) := by
  cases u with
  | inr s => rfl
  | inl c =>
    unfold passiveReady
    erw [Machine.runFrom_map, below_reads]
    have h := runFrom_readPassiveView (answersReads_below Empty e t) H c.n c.ρ c.ab c.sc c.tl c.W
    let g (x : SimSt P × RO.State P) := (PassiveSt.erase x.1, x.2)
    have hh := congrArg (fun a => ProbOracleComp.simulate
      (deviceAt (L := FLend P) (E := FSpec P) (Function.Embedding.refl V)) (g <$> a)) h
    dsimp only at hh
    erw [Functor.map_map, map_pure, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_pure] at hh
    exact hh

omit [Nonempty P.Table] in
@[simp] theorem attach_readyValue (H : RowHiding P) (t : RO.State P) (u) :
    (readyValue H t u).attach t.1 t.2 = inlinePassive H (u, t) := by
  cases u <;> rfl

private theorem bind_as_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    {p : m α} {f : α → β} {g : α → m β} (h : ∀ x, g x = pure (f x)) :
    p >>= g = f <$> p := by
  rw [funext h, bind_pure_comp]

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The table backend gives the audited simulator's functionality and network behavior after
initialization, for each possible activation and placement. -/
theorem below_warm {V : Type} (q : PassiveQ P) (e : (Empty ⊕ Empty) ⊕ PassiveL P q ↪ V)
    (s : PassiveSt P) (t : RO.State P) (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    (fun x => (x.1.1, x.1.2.attach x.2.1 x.2.2)) <$>
        (passiveBelow P e).runFrom (passiveWarm q s) t =
      ProbOracleComp.simulate (wireMap (compWires.trans e))
        (((simP P encS H).handle q).run (s.attach t.1 t.2)) := by
  rcases q with q | q
  · rfl
  cases q with
  | read i => rfl
  | inject i m => rfl
  | ro q => cases q <;> rfl
  | deliver i =>
    unfold passiveWarm
    erw [Machine.runFrom_bind, below_func, bind_map_left, map_bind]
    have hh := congrArg (ProbOracleComp.simulate (wireMap (compWires.trans e)))
      (deliver_retable t.1 t.2 (s.attach dfltTable (fun _ => 0)) i)
    erw [ProbOracleComp.simulate_map] at hh
    refine Eq.trans (bind_as_map ?_) hh
    intro x
    rfl

/-- One complete call of the table controller, including initialization on the first call. -/
theorem passiveTable_step (H : RowHiding P) (encS : ProbComp P.EncCoins) (q : PassiveQ P)
    (s : (PassiveCoins H ⊕ PassiveSt P) × RO.State P) :
    Prod.map id (inlinePassive H) <$> (((simPWith (ro P) encS H).handle q).run s) =
      ProbOracleComp.simulate (wireMap compWires) (((simP P encS H).handle q).run
        (inlinePassive H s)) := by
  erw [QMachine.comp_handle_run_below, Functor.map_map]
  change _ <$> (passiveBelow P (Function.Embedding.refl _)).runFrom
    (passiveReady H s.1 >>= fun v => passiveWarm q v >>= fun r => pure (r.1, Sum.inr r.2)) s.2 = _
  erw [Machine.runFrom_bind, below_ready, pure_bind, Machine.runFrom_bind, map_bind]
  have hh := below_warm q (Function.Embedding.refl _) (readyValue H s.2 s.1) s.2 encS H
  rw [attach_readyValue] at hh
  refine Eq.trans (bind_as_map ?_) hh
  intro x
  rfl

/-- The initial table simulator's state maps to the original state's law before any call. -/
theorem passiveTable_init (H : RowHiding P) (encS : ProbComp P.EncCoins) :
    (simP P encS H).init.eval =
      (simPWith (ro P) encS H).init.eval.map (inlinePassive H) := by
  change (simInit P encS H).eval = ((RO.init P >>= fun t =>
    (Sum.inl <$> passiveCoins encS H) >>= fun s => pure (s, t)) : ProbComp _).eval.map _
  simp only [simInit, RO.init, passiveCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, inlinePassive]

end QromOT.BatchOTq.Compact
