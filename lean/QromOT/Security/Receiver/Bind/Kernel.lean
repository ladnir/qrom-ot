module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Kernel steps whose kernel fills in fields: activation by activation

`QMachine.run_eq_of_kernel` compares an eager machine `M₁` with a lazy machine `M₂` through a
kernel `μ : M₂.State → PMF M₁.State`. In the bind steps the kernel always has the form
`μ s = ν.map (fill s)`: draw `z` from one law `ν`, and fill it into the fields of `s` that the lazy
machine has not sampled yet. This module reduces the step hypothesis of `run_eq_of_kernel`, for one
activation, to an identity of `PMF`s that does not mention the device:

* `kstep_sample`: both activations are classical (`sample` of a `ProbComp`, with the reply
  postprocessed by one function);
* `kstep_query`: both activations apply one device operation and leave the state, and filling in
  does not change the operation.

## Main definitions

* `KStep`: the step hypothesis of `QMachine.run_eq_of_kernel` at one activation.

## Main results

* `kstep_sample`, `kstep_query`: the two shapes of an activation.
* `keep_sample`, `keep_query`: the invariant hypothesis of `run_eq_of_kernel` for the two shapes.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Bind

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum

variable {O ιE : Type} {LE E : ιE → Type}

/-- The step hypothesis of `QMachine.run_eq_of_kernel` at the activation `q` from the state `s` of
the lazy machine `M₂`. -/
def KStep (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (μ : M₂.State → PMF M₁.State) (q : ιE) (s : M₂.State) : Prop :=
  ∀ {τ : Type} (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
      OracleSpec.empty x)) (t : τ),
    (μ s).bind (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) =
      (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).bind fun ((r, s'), t') =>
        (μ s').map fun s₁ => ((r, s₁), t')

/-- The invariant hypothesis of `QMachine.run_eq_of_kernel` at the activation `q` from `s`. -/
def KKeep (M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Inv : M₂.State → Prop) (q : ιE) (s : M₂.State) : Prop :=
  ∀ {τ : Type} (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
      OracleSpec.empty x)) (t : τ), ∀ r s' t',
    ((r, s'), t') ∈ (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).support → Inv s'

variable (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)

/-- **A classical activation.** Both activations sample a classical program and postprocess its
reply by one `f`. If drawing `z ∼ ν`, filling it in and running the eager program has the law of
running the lazy program and then filling in a fresh `z`, the step hypothesis holds. -/
theorem kstep_sample {Z ρ : Type} (ν : PMF Z) (fill : M₂.State → Z → M₁.State) (q : ιE)
    (s : M₂.State) (f : ρ → E q) (p₁ : M₁.State → ProbComp (ρ × M₁.State))
    (p₂ : ProbComp (ρ × M₂.State))
    (h₁ : ∀ z, (M₁.handle q).run (fill s z) =
      (fun r => (f r.1, r.2)) <$> ProbOracleComp.sample (p₁ (fill s z)))
    (h₂ : (M₂.handle q).run s = (fun r => (f r.1, r.2)) <$> ProbOracleComp.sample p₂)
    (h : ν.bind (fun z => (p₁ (fill s z)).eval) =
      p₂.eval.bind fun x => ν.map fun z => (x.1, fill x.2 z)) :
    KStep M₁ M₂ (fun s => ν.map (fill s)) q s := by
  intro τ oracle t
  rw [PMF.bind_map, h₂, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample]
  have hL : (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) ∘ fill s =
      fun z => ((p₁ (fill s z)).eval.map fun r => (f r.1, r.2)).map (·, t) := by
    funext z
    simp only [Function.comp_apply, h₁, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample, PMF.map_comp]
    rfl
  rw [hL]
  have hL' : (ν.bind fun z => ((p₁ (fill s z)).eval.map fun r => (f r.1, r.2)).map (·, t)) =
      ((ν.bind fun z => (p₁ (fill s z)).eval).map fun r => ((f r.1, r.2), t)) := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  rw [hL', h, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply, PMF.map_comp, Prod.map]
  rfl

/-- **A device activation.** Both activations apply the device operation `op` and reply `r`,
leaving the state unchanged; filling in leaves `op` unchanged. Then the step hypothesis holds. -/
theorem kstep_query {Z : Type} (ν : PMF Z) (fill : M₂.State → Z → M₁.State) (q : ιE)
    (s : M₂.State) (op : QOp (O ⊕ LE q)) (r : E q)
    (h₁ : ∀ z, (M₁.handle q).run (fill s z) =
      (ProbOracleComp.query (spec := QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl op) >>= fun _ => pure (r, fill s z)))
    (h₂ : (M₂.handle q).run s =
      (ProbOracleComp.query (spec := QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl op) >>= fun _ => pure (r, s))) :
    KStep M₁ M₂ (fun s => ν.map (fill s)) q s := by
  intro τ oracle t
  rw [PMF.bind_map, h₂, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hL : (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) ∘ fill s =
      fun z => (oracle (.inl op) t).bind fun x => PMF.pure ((r, fill s z), x.2) := by
    funext z
    simp only [Function.comp_apply, h₁, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  rw [hL, PMF.bind_comm, PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.map_comp]
  rfl

/-- The invariant is kept by a classical activation whose lazy program keeps it on its support. -/
theorem keep_sample {ρ : Type} (Inv : M₂.State → Prop) (q : ιE) (s : M₂.State) (f : ρ → E q)
    (p₂ : ProbComp (ρ × M₂.State))
    (h₂ : (M₂.handle q).run s = (fun r => (f r.1, r.2)) <$> ProbOracleComp.sample p₂)
    (h : ∀ x ∈ p₂.eval.support, Inv x.2) : KKeep M₂ Inv q s := by
  intro τ oracle t r s' t' hx
  rw [h₂, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp,
    PMF.mem_support_map_iff] at hx
  obtain ⟨x, hx, hxe⟩ := hx
  have : s' = x.2 := (congrArg (fun y => y.1.2) hxe).symm
  exact this ▸ h x hx

/-- The invariant is kept by an activation that returns `pure (r, s')` with `Inv s'`. -/
theorem keep_pure (Inv : M₂.State → Prop) (q : ιE) (s : M₂.State) (r : E q) (s' : M₂.State)
    (h₂ : (M₂.handle q).run s = pure (r, s')) (h : Inv s') : KKeep M₂ Inv q s := by
  intro τ oracle t r₁ s₁ t₁ hx
  rw [h₂, ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hx
  have : s₁ = s' := congrArg (fun y => y.1.2) hx
  exact this ▸ h

/-- A device activation that leaves the state keeps the invariant. -/
theorem keep_query (Inv : M₂.State → Prop) (q : ιE) (s : M₂.State) (op : QOp (O ⊕ LE q))
    (r : E q)
    (h₂ : (M₂.handle q).run s =
      (ProbOracleComp.query (spec := QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl op) >>= fun _ => pure (r, s))) (hs : Inv s) : KKeep M₂ Inv q s := by
  intro τ oracle t r' s' t' hx
  rw [h₂, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff]
    at hx
  obtain ⟨x, -, hx⟩ := hx
  simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hx
  have : s' = s := congrArg (fun y => y.1.2) hx
  exact this ▸ hs

end QromOT.BatchOTq.Receiver.Bind
