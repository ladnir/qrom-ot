module

public import QromOT.Security.OracleSimulation.ReceiverCoin
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-! # Adaptive receiver-network schedules after revealing the opposite tags -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverSchedule

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Hidden
  QromOT.BatchOTq.Receiver.HiddenSpike QromOT.BatchOTq.Receiver.Sim
  Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {R : RowsPart P} {τ α : Type} {Label : NetQ P → Type}

/-- The caller may perform its own stateful operations or activate the receiver network. -/
abbrev Calls {ι : Type} (I : ι → Type) (Label : NetQ P → Type) : ι ⊕ (Σ q, Label q) → Type :=
  Sum.elim I (fun _ => RoutedNetR (OTOutput P.Output) (NetR P))

/-- The external device and ideal functionality can carry arbitrary memory, including any
caller workspace. Each network call may select its own label, such as its lent-wire
embedding, and runs the audited simulator activation with the corresponding handler. -/
noncomputable def schedule {ι : Type} {I : ι → Type}
    (ext : (i : ι) → StateT τ PMF (I i))
    (dev : (q : NetQ P) → Label q → (x : _) → StateT τ PMF (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P) x)) :
    (q : _) → StateT (SimState P R × τ) PMF (Calls I Label q)
  | .inl i, (s,t) => (ext i t).map fun (a,t') => (a,s,t')
  | .inr ⟨q,l⟩, (s,t) => (ProbOracleComp.runWith (dev q l) (simNet q s) t).map
    fun ((a,s'),t') => (a,s',t')

private theorem noRevealAfter (s : SimState P R) (hs : afterTags s.phase) (q : NetQ P) :
    ¬ revealsOpposite q s := by
  cases q with
  | read | ro => exact id
  | deliver i | inject i m =>
    rintro ⟨_, _, _, he, _⟩
    rw [he] at hs
    exact hs

/-- After flight four, replacing the entire private opposite-tag table commutes with a
complete adaptive execution. The returned output, the external state and every simulator
field other than the private table agree jointly, including on stopped executions. -/
theorem afterReveal_run {ι : Type} {I : ι → Type} (ext : (i : ι) → StateT τ PMF (I i))
    (dev : (q : NetQ P) → Label q → (x : _) → StateT τ PMF (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P) x))
    (W : WTab P) (Z : ProbOracleComp (Calls I Label) α)
    (s : SimState P R) (t : τ) (hs : afterTags s.phase) :
    (ProbOracleComp.runWith (schedule ext dev) Z (s,t)).map
      (fun (v,s',t') => (v,setOpposite W s',t')) =
    ProbOracleComp.runWith (schedule ext dev) Z (setOpposite W s,t) := by
  let rep := fun (st : SimState P R × τ) => (setOpposite W st.1, st.2)
  apply ProbOracleComp.runWith_map_state_of_invariant (schedule ext dev) (schedule ext dev) rep
    (fun st => afterTags st.1.phase) _ _ Z (s,t) hs
  · rintro (i | ⟨q,l⟩) ⟨s,t⟩ h a ⟨s',t'⟩ hr
    · obtain ⟨⟨_,_⟩, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      cases eq
      exact h
    · obtain ⟨⟨⟨_,_⟩,_⟩, hy, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      cases eq
      exact afterTags_simNet _ q h (ProbOracleComp.mem_support_of_mem (dev q l) hy)
  · rintro (i | ⟨q,l⟩) ⟨s,t⟩ h
    · simp only [schedule, rep, PMF.map_comp]
      rfl
    · simp only [schedule, rep, simNet_setOpposite W s q (noRevealAfter s h q),
        ProbOracleComp.runWith_map, PMF.map_comp]
      rfl

section Deferred

variable {ι : Type} {I : ι → Type} (ext : (i : ι) → StateT τ PMF (I i))
    (dev : (q : NetQ P) → Label q → (x : _) → StateT τ PMF (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P) x))

/-- The opposite vector is drawn at the sole network transition that needs it. -/
noncomputable def deferred :
    (q : _) → StateT (SimState P R × τ) PMF (Calls I Label q)
  | .inl i, st => schedule ext dev (.inl i) st
  | .inr ⟨q,l⟩, (s,t) => by
    classical
    exact if revealsOpposite q s then
      (Probability.PMF.uniformOfFintype (P.Check → ZMod 2)).bind fun o =>
        (schedule ext dev (.inr ⟨q,l⟩) (setOpposite (fun p => o p.2.2) s,t)).map
          (fun (a,s',t') => (a,setOpposite s.x.1 s',t'))
    else schedule ext dev (.inr ⟨q,l⟩) (s,t)

/-- The fourth-flight frame contains the selected vector and advances exactly to wait5. -/
private def fourth (s : SimState P R) (f1 : P.Flight1) (ρ : P.Seed) (o : P.Check → ZMod 2) :
    RoutedNetR (OTOutput P.Output) (NetR P) × SimState P R :=
  let pkt := R.pkt s.T s.r s.η s.ξ f1 ρ
  let out := some (.f4 (pkt, tagsO s.r s.η s.T o ρ))
  (.inr out, {s with out, phase := .wait5, Hb := Function.update s.Hb pkt s.h})

private theorem reveal_step (s : SimState P R) (t : τ) (q : NetQ P) (l : Label q) (h : revealsOpposite q s) :
    ∃ (ρ : P.Seed) (k : (P.Check → ZMod 2) → RoutedNetR (OTOutput P.Output) (NetR P) × SimState P R),
      (∀ o, afterTags (k o).2.phase) ∧
      ∀ W : WTab P, schedule ext dev (.inr ⟨q,l⟩) (setOpposite W s,t) =
        PMF.pure ((k (fun j => W (s.η,ρ,j))).1, setOpposite W (k (fun j => W (s.η,ρ,j))).2,t) := by
  cases q with
  | read | ro => exact h.elim
  | deliver i =>
    obtain ⟨hi,f1,ρ,hp,hm⟩ := h
    refine ⟨ρ, fourth {s with rOut := some (.f3 ρ)} f1 ρ, fun _ => trivial, fun W => ?_⟩
    have ho : (setOpposite W s).rOut = some (.f3 ρ) := hm
    have hph : (setOpposite W s).phase = .wait3 f1 := hp
    simp only [schedule, simNet, hi, ho, ↓reduceIte, simSend, hph, map_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | inject i m =>
    obtain ⟨hi,f1,ρ,hp,rfl⟩ := h
    refine ⟨ρ, fourth {s with rOut := some (.f3 ρ)} f1 ρ, fun _ => trivial, fun W => ?_⟩
    have hph : (setOpposite W s).phase = .wait3 f1 := hp
    simp only [schedule, simNet, hi, ↓reduceIte, simSend, hph, map_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl

/-- Once the simulator has produced flight four, both schedules continue identically for
each fixed state. -/
private theorem after_deferred (Z : ProbOracleComp (Calls I Label) α)
    (s : SimState P R) (t : τ) (hs : afterTags s.phase) :
    ProbOracleComp.runWith (schedule ext dev) Z (s,t) = ProbOracleComp.runWith (deferred ext dev) Z (s,t) := by
  have hh := ProbOracleComp.runWith_map_state_of_invariant (schedule ext dev) (deferred ext dev)
    id (fun st : SimState P R × τ => afterTags st.1.phase) ?_ ?_ Z (s,t) hs
  · exact (PMF.map_id _).symm.trans hh
  · rintro (i | ⟨q,l⟩) ⟨s,t⟩ h a ⟨s',t'⟩ hr
    · obtain ⟨⟨_,_⟩, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      cases eq
      exact h
    · obtain ⟨⟨⟨_,_⟩,_⟩, hy, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      cases eq
      exact afterTags_simNet _ q h (ProbOracleComp.mem_support_of_mem (dev q l) hy)
  · rintro (i | ⟨q,l⟩) ⟨s,t⟩ h
    · exact PMF.map_id _
    · change PMF.map id _ = deferred ext dev (.inr ⟨q,l⟩) (s,t)
      rw [PMF.map_id]
      simp only [deferred, noRevealAfter s h q, ↓reduceIte]

/-- The caller output and state of the external handlers after the interaction. -/
noncomputable abbrev observed (O : (q : _) → StateT (SimState P R × τ) PMF (Calls I Label q))
    (Z : ProbOracleComp (Calls I Label) α) (s : SimState P R) (t : τ) : PMF (α × τ) :=
  (ProbOracleComp.runWith O Z (s,t)).map fun (a,_,u) => (a,u)

private theorem observed_after (Z : ProbOracleComp (Calls I Label) α)
    (W W' : WTab P) (s : SimState P R) (t : τ) (hs : afterTags s.phase) :
    observed (schedule ext dev) Z (setOpposite W s) t =
      observed (deferred ext dev) Z (setOpposite W' s) t := by
  unfold observed
  rw [← after_deferred ext dev Z (setOpposite W' s) t hs, ← afterReveal_run ext dev W' Z s t hs,
    ← afterReveal_run ext dev W Z s t hs, PMF.map_comp, PMF.map_comp]
  rfl

private theorem observed_query {q : ι ⊕ (Σ q, Label q)}
    (O : (q : _) → StateT (SimState P R × τ) PMF (Calls I Label q))
    (Z : Calls I Label q → ProbOracleComp (Calls I Label) α) (s : SimState P R) (t : τ) :
    observed O (ProbOracleComp.query q >>= Z) s t =
      (O q (s,t)).bind fun (a,s',t') => observed O (Z a) s' t' := by
  unfold observed
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]

/-- Complete adaptive network schedules have the same joint caller output and external
state when the initial opposite table is replaced by a check vector sampled at its sole
use. No completion, determinism or bound on the external handlers is required. -/
theorem deferred_run (Z : ProbOracleComp (Calls I Label) α) (s : SimState P R) (t : τ) :
    (Probability.PMF.uniformOfFintype (WTab P)).bind
        (fun W => observed (schedule ext dev) Z (setOpposite W s) t) =
      observed (deferred ext dev) Z s t := by
  induction Z using ProbOracleComp.induction generalizing s t with
  | pure a =>
    simp only [observed, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind n c ih =>
    simp only [observed, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      Function.comp_apply, PMF.map_bind]
    rw [PMF.bind_comm]
    congr 1
    funext a
    exact ih a s t
  | query_bind q c ih =>
    simp only [observed_query]
    have pass (D : PMF (Calls I Label q × SimState P R × τ))
        (hw : ∀ W, schedule ext dev q (setOpposite W s,t) =
          D.map (fun (a,s',t') => (a,setOpposite W s',t')))
        (hd : deferred ext dev q (s,t) = D) :
        (Probability.PMF.uniformOfFintype (WTab P)).bind (fun W =>
          (schedule ext dev q (setOpposite W s,t)).bind fun (a,s',t') =>
            observed (schedule ext dev) (c a) s' t') =
        (deferred ext dev q (s,t)).bind (fun (a,s',t') => observed (deferred ext dev) (c a) s' t') := by
      simp only [hw, hd, PMF.bind_map]
      rw [PMF.bind_comm]
      congr 1
      funext ⟨a,s',t'⟩
      exact ih a s' t'
    cases q with
    | inl i =>
      apply pass (schedule ext dev (.inl i) (s,t)) _ rfl
      intro W
      rw [schedule, schedule, PMF.map_comp]
      rfl
    | inr ql =>
      rcases ql with ⟨q,l⟩
      by_cases h : revealsOpposite q s
      · obtain ⟨ρ,k,ha,hW⟩ := reveal_step ext dev s t q l h
        simp only [deferred, h, ↓reduceIte, hW]
        erw [PMF.bind_bind, ← oppositeTags_uniform s.η ρ, PMF.bind_map]
        congr 1
        funext W
        dsimp only [Function.comp_apply]
        erw [PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
        exact observed_after ext dev _ _ _ _ _ (ha _)
      · apply pass (schedule ext dev (.inr ⟨q,l⟩) (s,t)) _ (by simp only [deferred, h, ↓reduceIte])
        intro W
        simp only [schedule, simNet_setOpposite W s q h, ProbOracleComp.runWith_map, PMF.map_comp]
        rfl
end Deferred
end QromOT.BatchOTq.Compact.ReceiverSchedule
