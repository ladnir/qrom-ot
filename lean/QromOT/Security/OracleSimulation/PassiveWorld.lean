module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.OracleSimulation.PassiveInline
public import QromOT.Security.OracleSimulation.Interchange
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-! # The passive ideal world's table and compressed executions -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

private abbrev shifted {O O' : Type} (e : O ≃ O') (L : Type) :=
  (Equiv.sumCongr e (Equiv.refl L)).toEmbedding

private theorem below_shift {O O' OF L ι β : Type} {LJ J : ι → Type}
    (F : Parallel.Closed OF LJ J) (e : O ≃ O') (p : ProbOracleComp (QPorts (O ⊕ L) LJ J) β)
    (s : F.State) :
    (F.below O' (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (wireMap (shifted e L)) p) s =
      ProbOracleComp.simulate (wireMap (shifted (Equiv.sumCongr e (Equiv.refl OF)) L))
        ((F.below O (Function.Embedding.refl _)).runFrom p s) := by
  let u := shifted e L
  let v := shifted (Equiv.sumCongr e (Equiv.refl OF)) L
  refine (Machine.runFrom_simulate_left (F.below O' (Function.Embedding.refl _))
    (F.below O (Function.Embedding.refl _)) id (wireMap u) (wireMap v) (fun q t => ?_) p s).trans ?_
  · change _ = Prod.map id id <$> _
    erw [Prod.map_id, id_map]
    rcases q with op | ⟨j, w⟩
    · change (F.below O' _).runFrom (ProbOracleComp.query (.inl (op.map u))) t = _
      erw [Machine.runFrom_query, QMachine.below_handle_inl, QMachine.below_handle_inl,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
      cases op with
      | mk k w a =>
        have hw : (w.trans u).trans (compWires.trans (Function.Embedding.refl _)) =
            (w.trans (compWires.trans (Function.Embedding.refl _))).trans v := by
          ext x
          cases h : w x <;> simp [u, v, shifted, h]
        cases a <;> simp only [wireMap, QOp.map] <;> erw [hw]
    · change (F.below O' _).runFrom (ProbOracleComp.query (.inr ⟨j, w.trans u⟩)) t = _
      erw [Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr,
        simulate_wireMap_wireMap]
      congr 2
      ext x
      cases x with
      | inl => rfl
      | inr x => cases h : w x <;> simp [innerWires, resolve, u, v, shifted, h]
  · change id <$> _ = _
    exact id_map _

private theorem lifted_step {O O' ιP ιF ιE : Type} {LP EP : ιP → Type} {LF EF : ιF → Type}
    {LE E : ιE → Type} (e : O ≃ O') (A : QMachine O LF EF LE E) (B : QMachine O' LF EF LE E)
    (f : B.State → A.State)
    (h : ∀ q s, Prod.map id f <$> (B.handle q).run s =
      ProbOracleComp.simulate (wireMap (shifted e (LE q))) ((A.handle q).run (f s)))
    (q : ιP ⊕ ιE) (s : B.State) :
    Prod.map id f <$> ((B.liftRight LP EP).handle q).run s =
      ProbOracleComp.simulate (wireMap (shifted e (Sum.elim LP LE q)))
        (((A.liftRight LP EP).handle q).run (f s)) := by
  cases q with
  | inl p =>
    erw [QMachine.liftRight_handle_inl, QMachine.liftRight_handle_inl,
      Functor.map_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  | inr q =>
    erw [QMachine.liftRight_handle_inr, QMachine.liftRight_handle_inr,
      QMachine.simulate_wireMap_liftImports, ← h, ProbOracleComp.simulate_map]
    rfl

/-- An activation-preserving state map and a private wire relabelling lift through any closed
machine answering the imports. -/
private theorem comp_run_map {O O' OF ιJ ιE : Type} [Wires O] [Wires O'] [Wires OF]
    {LJ J : ιJ → Type} {LE E : ιE → Type} (e : O ≃ O') (A : QMachine O LJ J LE E)
    (B : QMachine O' LJ J LE E) (F : Parallel.Closed OF LJ J) (f : B.State → A.State)
    (hi : A.init.eval = B.init.eval.map f)
    (h : ∀ q s, Prod.map id f <$> (B.handle q).run s =
      ProbOracleComp.simulate (wireMap (shifted e (LE q))) ((A.handle q).run (f s))) :
    RunEq (B.comp F) (A.comp F) := by
  let v := Equiv.sumCongr e (Equiv.refl OF)
  intro W Ref α _ _ _ Z ρ
  refine Eq.trans (QMachine.run_eq_of_map (B.comp F) (QMachine.place (A.comp F) v)
    (Prod.map f id) ?_ ?_ Z ρ) (QMachine.place_run (A.comp F) v Z ρ)
  · change (A.comp F).init.eval = (B.comp F).init.eval.map _
    rw [QMachine.comp_init_eval, QMachine.comp_init_eval, hi, PMF.map_bind]
    congr 1
    funext t
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  · intro q s
    change _ <$> _ = ProbOracleComp.simulate (wireMap (shifted v _)) _
    erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
      ProbOracleComp.simulate_map, Functor.map_map, ← below_shift]
    have hh := congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
      (F.below O' (Function.Embedding.refl _)).runFrom p s.2) (h q s.1)
    dsimp only at hh
    erw [Machine.runFrom_map, Functor.map_map] at hh
    exact hh

/-- An initialized state correspondence for an open controller survives composition with
an arbitrary closed service, including direct calls on the outer party port. -/
theorem liftRight_comp_run_map {O O' OF ιJ ιE ιP : Type} [Wires O] [Wires O'] [Wires OF]
    {LJ J : ιJ → Type} {LE E : ιE → Type} (LP EP : ιP → Type)
    (e : O ≃ O') (A : QMachine O LJ J LE E) (B : QMachine O' LJ J LE E)
    (F : Parallel.Closed OF (Sum.elim LP LJ) (EP ⊕ₒ J)) (f : B.State → A.State)
    (hi : A.init.eval = B.init.eval.map f)
    (h : ∀ q s, Prod.map id f <$> (B.handle q).run s =
      ProbOracleComp.simulate (wireMap (Equiv.sumCongr e (Equiv.refl (LE q))).toEmbedding)
        ((A.handle q).run (f s))) :
    RunEq ((B.liftRight LP EP).comp F) ((A.liftRight LP EP).comp F) :=
  comp_run_map e _ _ F f hi (lifted_step e A B f h)

/-- State and private wire correspondence on simulator calls lifts to the native ideal world,
including party-only schedules and termination before any simulator call. -/
theorem idealWorld_map {P : Params} {O O' : Type} [Wires O] [Wires O']
    (e : O ≃ O') (A : Simulator P O) (B : Simulator P O') (f : B.State → A.State)
    (hi : A.init.eval = B.init.eval.map f)
    (h : ∀ q s, Prod.map id f <$> (B.handle q).run s =
      ProbOracleComp.simulate (wireMap (Equiv.sumCongr e (Equiv.refl (PassiveL P q))).toEmbedding)
        ((A.handle q).run (f s))) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld B κ C) (idealWorld A κ C) :=
  comp_run_map e (A.liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
    (B.liftRight _ _) (((idealProtocol P) κ C).routeCorrupt C) f hi (lifted_step e A B f h)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Exact law of the table controller in the passive ideal world. -/
theorem simPTable_run (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :
    RunEq (idealWorld (simPWith (ro P) encS H) κ ∅) (WidP P encS H κ) := by
  apply idealWorld_map (Equiv.equivOfIsEmpty _ _) (simP P encS H) _ (inlinePassive H)
    (passiveTable_init H encS)
  intro q s
  refine (passiveTable_step H encS q s).trans ?_
  congr 2
  ext x
  cases x with
  | inl x => exact x.elim
  | inr => rfl

/-- Replacing the passive simulator's tables by the paired compressed oracle preserves every
client's output law on every initial joint state. -/
theorem simPc_run (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :
    RunEq (idealWorld (simPc encS H) κ ∅) (WidP P encS H κ) := by
  intro W Ref α _ _ _ Z ρ
  exact (Interchange.idealWorld_congr (passiveController encS H) (protocolCompressed_run P) κ ∅ Z ρ).trans
    (simPTable_run encS H κ Z ρ)

end QromOT.BatchOTq.Compact
