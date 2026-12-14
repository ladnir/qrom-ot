module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Truncation
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Probability.PMF.Bind

/-!
# Step 4′, generic tools: truncated runs, final states of compositions, costs

Machine-level lemmas that step 4′ needs and cslib does not have yet. All are about cslib's
`QMachine`, its `runState`, and `OracleComp.untilCall` (T3).

* `runWith_untilCall_map`, `runState_untilCall_map`: **an exact step up to the stop**. If the
  activations of `M₂` from `g s` are those of `M₁` from `s` with the state mapped by `g`, on the
  states `Inv`, and `Inv` holds until the first stopping call, then the truncated runs have the same
  law, with the final state mapped by `g`. Unlike `QMachine.run_eq_of_map`, nothing is asked of the
  two machines after the stop, and the final state is kept.
* `host_runFrom_comp`, `runState_comp`: **the final state of a composition** `A.comp P`: running a
  program against it is running, against `P`, the program that draws `A`'s initial state and runs
  the program against the hosted `A` from it, returning `A`'s final state. The `runState` twin of
  `QMachine.run_comp`.
* `runState_map`: postprocessing the output.
* `isCostBounded_runFrom`: a program run against a machine whose activation for `q` costs at most
  `c q` costs at most the program's budget (the cost-through-simulation lemma).
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Rows

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### An exact step up to the stop, against a stateful oracle -/

section Until

variable {ι : Type} {spec : ι → Type} {α β : Type}

theorem untilCall_pure (stop : (q : ι) → spec q → Option β) (a : α) :
    OracleComp.untilCall stop (PFunctor.FreeM.pure a : OracleComp spec α) = pure none :=
  rfl

theorem untilCall_liftBind (stop : (q : ι) → spec q → Option β) (q : ι)
    (cont : spec q → OracleComp spec α) :
    OracleComp.untilCall stop (PFunctor.FreeM.liftBind q cont : OracleComp spec α) =
      (PFunctor.FreeM.liftBind q fun r => match stop q r with
        | some b => pure (some b)
        | none => OracleComp.untilCall stop (cont r) : OracleComp spec (Option β)) := by
  unfold OracleComp.untilCall
  change (PFunctor.FreeM.liftBind q (fun r => Prod.fst <$> (match stop q r with
    | some b => pure (some b, cont r)
    | none => OracleComp.splitAt stop (cont r))) : OracleComp spec (Option β)) = _
  refine congrArg (PFunctor.FreeM.liftBind (P := ⟨ι, spec⟩) q) (funext fun r => ?_)
  cases stop q r <;> rfl

/-- **An exact step up to the stop.** If, from the states `Inv`, every call of `h₂` from `g t` is
the call of `h₁` from `t` with the state mapped by `g`, and `Inv` holds after every call that does
not stop, the runs truncated at the first stopping call have the same law, the final state mapped
by `g`. -/
theorem runWith_untilCall_map {τ₁ τ₂ : Type} (h₁ : (q : ι) → τ₁ → PMF (spec q × τ₁))
    (h₂ : (q : ι) → τ₂ → PMF (spec q × τ₂)) (stop : (q : ι) → spec q → Option β)
    (Inv : τ₁ → Prop) (g : τ₁ → τ₂)
    (hstep : ∀ q t, Inv t → (h₁ q t).map (Prod.map id g) = h₂ q (g t))
    (hkeep : ∀ q t, Inv t → ∀ x ∈ (h₁ q t).support, stop q x.1 = none → Inv x.2)
    (Z : OracleComp spec α) (t : τ₁) (ht : Inv t) :
    (OracleComp.runWith h₁ (OracleComp.untilCall stop Z) t).map (Prod.map id g) =
      OracleComp.runWith h₂ (OracleComp.untilCall stop Z) (g t) := by
  induction Z generalizing t with
  | pure a =>
    rw [untilCall_pure]
    change (PMF.pure (none, t)).map _ = PMF.pure (none, g t)
    rw [PMF.pure_map]
    rfl
  | liftBind q cont ih =>
    rw [untilCall_liftBind]
    change ((h₁ q t).bind fun r => OracleComp.runWith h₁ (match stop q r.1 with
        | some b => pure (some b)
        | none => OracleComp.untilCall stop (cont r.1)) r.2).map _ =
      (h₂ q (g t)).bind fun r => OracleComp.runWith h₂ (match stop q r.1 with
        | some b => pure (some b)
        | none => OracleComp.untilCall stop (cont r.1)) r.2
    rw [← hstep q t ht, PMF.bind_map, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    change _ = OracleComp.runWith h₂ (match stop q r.1 with
        | some b => pure (some b)
        | none => OracleComp.untilCall stop (cont r.1)) (g r.2)
    revert hr
    rcases r with ⟨r, u⟩
    intro hr
    cases hs : stop q r with
    | some b =>
      change (PMF.pure (some b, u)).map _ = PMF.pure (some b, g u)
      rw [PMF.pure_map]
      rfl
    | none => exact ih r u (hkeep q t ht (r, u) hr hs)

end Until

/-! ### For closed machines -/

section Machines

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α β : Type}
  {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **An exact step by a map of states, up to the stop.** Let `g` map the states of `M₁` to those
of `M₂`, carrying the initial law of `M₁` to that of `M₂`. Suppose that on the states `Inv`, which
contain the initial ones, every activation of `M₂` from `g s` is the activation of `M₁` from `s`
with its final state mapped by `g` (`hstep`), and that an activation from `Inv` that does not stop
ends in `Inv` (`hkeep`). Then the runs truncated at the first stopping call have the same joint law
of output and final state, up to `g`. -/
theorem runState_untilCall_map (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (stop : (q : ιE) → E q → Option β) (Inv : M₁.State → Prop) (g : M₁.State → M₂.State)
    (hinit : M₂.init.eval = M₁.init.eval.map g) (hinv : ∀ s ∈ M₁.init.eval.support, Inv s)
    (hstep : ∀ q s, Inv s →
      (fun x => (x.1, g x.2)) <$> (M₁.handle q).run s = (M₂.handle q).run (g s))
    (hkeep : ∀ (q : ιE) (s : M₁.State), Inv s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M₁.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M₁.handle q).run s) t).support →
        stop q x.1.1 = none → Inv x.1.2)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M₁.runState (OracleComp.untilCall (QMachine.portStop stop) Z) ρ).map
        (fun x => (x.1, g x.2)) =
      M₂.runState (OracleComp.untilCall (QMachine.portStop stop) Z) ρ := by
  rw [QMachine.runState_eq_closedCall, QMachine.runState_eq_closedCall, hinit, PMF.map_bind,
    PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  simp only [Function.comp_apply]
  have key : (ProbOracleComp.runWith (QMachine.closedCall M₁ WZ Ref)
        (OracleComp.untilCall (QMachine.portStop stop) Z) (s, zeroExtend ρ (Wires.card O))).map
        (Prod.map id (Prod.map g id)) =
      ProbOracleComp.runWith (QMachine.closedCall M₂ WZ Ref)
        (OracleComp.untilCall (QMachine.portStop stop) Z) (g s, zeroExtend ρ (Wires.card O)) := by
    unfold ProbOracleComp.runWith
    refine runWith_untilCall_map _ _ (QMachine.portStop stop) (fun st => Inv st.1)
      (Prod.map g id) ?_ ?_ Z (s, zeroExtend ρ (Wires.card O)) (hinv s hs)
    · rintro (n | op | ⟨q, e⟩) ⟨s', d⟩ hs'
      · change ((ProbComp.unifOracle n).map (·, (s', d))).map _ =
          (ProbComp.unifOracle n).map (·, (g s', d))
        rw [PMF.map_comp]
        rfl
      · change (QMachine.closedCall M₁ WZ Ref (.inl op) (s', d)).map _ =
          QMachine.closedCall M₂ WZ Ref (.inl op) (g s', d)
        rw [QMachine.closedCall_inl, QMachine.closedCall_inl, PMF.map_comp]
        rfl
      · change (QMachine.closedCall M₁ WZ Ref (.inr ⟨q, e⟩) (s', d)).map _ =
          QMachine.closedCall M₂ WZ Ref (.inr ⟨q, e⟩) (g s', d)
        rw [QMachine.closedCall_inr_eq_map, QMachine.closedCall_inr_eq_map, ← hstep q s' hs',
          ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
        rfl
    · rintro (n | op | ⟨q, e⟩) ⟨s', d⟩ hs' x hx hst
      · change x ∈ ((ProbComp.unifOracle n).map (·, (s', d))).support at hx
        obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
        exact hs'
      · change x ∈ (QMachine.closedCall M₁ WZ Ref (.inl op) (s', d)).support at hx
        rw [QMachine.closedCall_inl, PMF.mem_support_map_iff] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact hs'
      · change x ∈ (QMachine.closedCall M₁ WZ Ref (.inr ⟨q, e⟩) (s', d)).support at hx
        rw [QMachine.closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hkeep q s' hs' _ d y hy hst
  rw [← key, PMF.map_comp, PMF.map_comp]
  rfl

/-- **Postprocessing the output** of a program run against a closed machine. -/
theorem runState_map (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) {γ : Type}
    (f : α → γ) (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.runState (f <$> Z) ρ = (M.runState Z ρ).map (Prod.map f id) := by
  unfold QMachine.runState
  have hp : (ProbOracleComp.sample M.init >>= fun s => (M.host WZ).runFrom (f <$> Z) s) =
      Prod.map f id <$>
        (ProbOracleComp.sample M.init >>= fun s => (M.host WZ).runFrom Z s) := by
    rw [map_bind]
    refine bind_congr fun s => ?_
    rw [Machine.runFrom_map]
  rw [hp, ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
  rfl

end Machines

/-! ### The final state of a composition -/

section Comp

variable {OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

theorem map_prodMap_id' {m : Type → Type} [Functor m] [LawfulFunctor m] {β σ : Type}
    (x : m (β × σ)) : Prod.map _root_.id _root_.id <$> x = x := by
  rw [Prod.map_id]
  exact id_map x

/-- **Running against a hosted composition** from a pair of states: the program run against the
hosted outer machine, run against the inner machine hosted beside the caller's and the outer
machine's wires, with the states reassociated and the wires put back in the local order. -/
theorem host_runFrom_comp (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (WC : Type)
    (Z : ProbOracleComp (QPorts WC LE E) α) (sA : A.State) (sP : P.State) :
    ((A.comp P).host WC).runFrom Z (sA, sP) =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        (Equiv.prodAssoc _ _ _ <$> (P.host (WC ⊕ OA)).runFrom ((A.host WC).runFrom Z sA) sP) := by
  have h := Machine.runFrom_simulate_self ((A.comp P).host WC)
    ((A.host WC).comp (P.host (WC ⊕ OA))) _root_.id
    (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
    (fun q s => (QMachine.host_comp_handle A P WC q s).trans (map_prodMap_id' _).symm) Z (sA, sP)
  rw [← Machine.runFrom_comp]
  exact h.trans (map_prodMap_id' _)

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The final state of a closed composition**: running a program against `A.comp P` is running,
against `P`, the program that draws `A`'s initial state and runs the program against the hosted
`A` from it, with `A`'s register appended in `|0⟩`; the outer state is returned beside the output.
The `runState` twin of `QMachine.run_comp`. -/
theorem runState_comp [Wires OA] [Wires OP] (A : QMachine OA LJ J LE E)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (A.comp P).runState Z ρ =
      (P.runState (ProbOracleComp.sample A.init >>= fun sA => (A.host WZ).runFrom Z sA)
        (zeroExtend ρ (Wires.card OA))).map (Equiv.prodAssoc _ _ _) := by
  have hi : (A.comp P).init.eval =
      P.init.eval.bind fun sP => A.init.eval.bind fun sA => PMF.pure (sA, sP) := by
    simp only [QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure]
  unfold QMachine.runState
  rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, hi]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind, Machine.runFrom_bind,
    Machine.runFrom_sample, bind_map_left, ProbOracleComp.runWith_sample_bind]
  refine congrArg (PMF.bind _) (funext fun sP => ?_)
  refine congrArg (PMF.bind _) (funext fun sA => ?_)
  rw [host_runFrom_comp, ← relabelState_sumAssoc_zeroExtend, runWith_closedHandler_wireMap_fst,
    ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext fun x => rfl)

end Comp

/-! ### Costs through a machine -/

/-- **The cost-through-simulation lemma**: a program run against a machine whose activation for
`q` (and whose private sample of `unifFin n`) costs at most what the program's call costs, costs
at most the program's budget. -/
theorem isCostBounded_runFrom {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}
    (M : Machine I E) {c : ℕ ⊕ ιE → ℕ} {c' : ℕ ⊕ ιI → ℕ} (hc' : ∀ n, c' (.inl n) = 0)
    (hq : ∀ q s, OracleComp.IsCostBounded c' ((M.handle q).run s) (c (.inr q)))
    {Z : ProbOracleComp E α} {n : ℕ} (h : OracleComp.IsCostBounded c Z n) (s : M.State) :
    OracleComp.IsCostBounded c' (M.runFrom Z s) n := by
  refine OracleComp.IsCostBounded.run_interpret (fun q s => ?_) h s
  rcases q with k | q
  · change OracleComp.IsCostBounded c' (OracleComp.query (spec := probOracleSpec I) (.inl k) >>=
      fun a => pure (a, s)) _
    refine ((OracleComp.IsCostBounded.query (cost := c') (.inl k)).bind
      fun a => .pure _ 0).mono ?_
    rw [hc']
    exact Nat.zero_le _
  · exact hq q s

/-- A private sample costs nothing on a cost that charges no sample. -/
theorem isCostBounded_sample {ι : Type} {spec : ι → Type} {γ : Type} {c : ℕ ⊕ ι → ℕ}
    (hc : ∀ n, c (.inl n) = 0) (p : ProbComp γ) :
    OracleComp.IsCostBounded c (ProbOracleComp.sample (spec := spec) p) 0 :=
  (ProbOracleComp.isCostBounded_sample (fun q => c (.inr q)) p).of_le fun q => by
    rcases q with n | q
    · rw [hc]
      exact le_rfl
    · exact le_rfl

end QromOT.BatchOTq.Receiver.Rows
