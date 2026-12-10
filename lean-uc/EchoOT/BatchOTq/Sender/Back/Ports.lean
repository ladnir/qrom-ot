import EchoOT.BatchOTq.Sender.Back.Core

/-!
# Kernel steps of the core handler, port by port

`coreHandle_kstep` reduces the `step` hypothesis of `QMachine.run_eq_of_kernel` for two `SFix`
machines (with any knobs) to the kernel identities of the party port and of the classical
activations `netStepC`, for a kernel that keeps the main table and every hash call; the oracle
ranges over all stateful oracles. `flatCore_kstep` does the same for the flat machine `SFlat`
(the composite with `hashTable P`). `coreHandle_kkeep`, `flatCore_kkeep`: the `keep` hypothesis.
-/

namespace EchoOT.BatchOTq.Sender.Back

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

theorem bind_pure_kernel {σ ρ : Type} (μ : σ → PMF σ) (c : σ) (r : ρ) :
    (μ c).bind (fun s₁ => PMF.pure (r, s₁)) =
      (PMF.pure (r, c)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind]
  rfl

section Ports

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

/-! #### The activations, written out -/

theorem coreHandle_party (kn : Knobs) (i : Fin 2) (x : BatchInput P) (c : Core P) :
    (coreHandle scfg kn (.inl (i, x))).run c =
      pure (if i = 0 then (none, c) else inputCore x c) := rfl

theorem coreHandle_adv (kn : Knobs) (y : Fin 2 × BatchInput P) (c : Core P) :
    (coreHandle scfg kn (.inr (.inl y))).run c = pure (.inl none, c) := rfl

theorem netAct_eq (kn : Knobs) (nq : NetQ P) (c : Core P) {V : Type} :
    netAct (V := V) scfg kn nq c = callH (netCall c nq) >>= fun a =>
      ProbOracleComp.sample (netStepC scfg kn c nq a) >>= fun r => pure (Sum.inr r.1, r.2) := rfl

theorem coreHandle_main (kn : Knobs) (c : Core P) :
    (coreHandle scfg kn (.inr (.inr (.ro .mainQuery)))).run c =
      ProbOracleComp.query
        (spec := HashPorts P (Empty ⊕ RLend P (.inr (.inr (.ro .mainQuery)))))
        (.inl (mainGateOp P c.T Function.Embedding.inr)) >>= fun _ => pure (.inr none, c) := rfl

theorem coreHandle_bind (kn : Knobs) (c : Core P) :
    (coreHandle scfg kn (.inr (.inr (.ro .bindQuery)))).run c =
      callQuery (V := Empty ⊕ RLend P (.inr (.inr (.ro .bindQuery)))) Function.Embedding.inr
        >>= fun _ => pure (.inr none, c) := rfl

/-! #### Kernel steps -/

/-- A classical network activation, at a kernel step. -/
theorem netAct_kstep (kn₁ kn₂ : Knobs) (μ : Core P → PMF (Core P)) (c : Core P) (nq : NetQ P)
    {V : Type}
    (hcall : ∀ s₁ ∈ (μ c).support, netCall s₁ nq = netCall c nq)
    (hnet : ∀ a, (μ c).bind (fun s₁ => (netStepC scfg kn₁ s₁ nq a).eval) =
      (netStepC scfg kn₂ c nq a).eval.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)) :
    KStepH (fun s => netAct (V := V) scfg kn₁ nq s) (fun s => netAct (V := V) scfg kn₂ nq s)
      μ c := by
  refine kstepH_of_runsAs (fun s => netAct (V := V) scfg kn₁ nq s)
    (fun s => netAct (V := V) scfg kn₂ nq s) μ c (callH (netCall c nq))
    (fun s₁ a => (netStepC scfg kn₁ s₁ nq a).eval)
    (fun a => (netStepC scfg kn₂ c nq a).eval) Sum.inr (fun s₁ hs₁ => ?_) ?_ hnet
  · refine runsAs_sample (fun s => netAct (V := V) scfg kn₁ nq s) s₁ (callH (netCall c nq))
      (netStepC scfg kn₁ s₁ nq) Sum.inr ?_
    rw [netAct_eq, hcall s₁ hs₁]
  · exact runsAs_sample (fun s => netAct (V := V) scfg kn₂ nq s) c (callH (netCall c nq))
      (netStepC scfg kn₂ c nq) Sum.inr (netAct_eq scfg kn₂ nq c)

/-- The `keep` hypothesis at a classical network activation. -/
theorem netAct_kkeep (kn : Knobs) (Inv : Core P → Prop) (c : Core P) (nq : NetQ P) {V : Type}
    (hnet : ∀ a, ∀ x ∈ (netStepC scfg kn c nq a).eval.support, Inv x.2) :
    KKeepH (fun s => netAct (V := V) scfg kn nq s) Inv c :=
  kkeepH_of_runsAs (fun s => netAct (V := V) scfg kn nq s) Inv c (callH (netCall c nq))
    (fun a => (netStepC scfg kn c nq a).eval) Sum.inr
    (runsAs_sample (fun s => netAct (V := V) scfg kn nq s) c (callH (netCall c nq))
      (netStepC scfg kn c nq) Sum.inr (netAct_eq scfg kn nq c)) hnet

/-- **A kernel step of `coreHandle`, at every port**, from the kernel identities of the party
port (`hin`) and of the classical activations (`hnet`), for a kernel that keeps the main table
(`hT`) and the hash call of every network activation (`hcall`). The two sides may have different
knobs. -/
theorem coreHandle_kstep (kn₁ kn₂ : Knobs) (μ : Core P → PMF (Core P)) (c : Core P)
    (hT : ∀ s₁ ∈ (μ c).support, s₁.T = c.T)
    (hcall : ∀ s₁ ∈ (μ c).support, ∀ nq, netCall s₁ nq = netCall c nq)
    (hin : ∀ x : BatchInput P,
      (μ c).bind (fun s₁ => PMF.pure (inputCore x s₁)) =
        (PMF.pure (inputCore x c)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (hnet : ∀ nq a, (μ c).bind (fun s₁ => (netStepC scfg kn₁ s₁ nq a).eval) =
      (netStepC scfg kn₂ c nq a).eval.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (q : RIdx P) :
    KStepH (fun s => (coreHandle scfg kn₁ q).run s) (fun s => (coreHandle scfg kn₂ q).run s)
      μ c := by
  rcases q with ⟨i, x⟩ | y | nq
  · refine kstepH_of_runsAs (fun s => (coreHandle scfg kn₁ (.inl (i, x))).run s)
      (fun s => (coreHandle scfg kn₂ (.inl (i, x))).run s) μ c (pure ())
      (fun s₁ _ => PMF.pure (if i = 0 then (none, s₁) else inputCore x s₁))
      (fun _ => PMF.pure (if i = 0 then (none, c) else inputCore x c)) id
      (fun s₁ _ => runsAs_pure _ s₁ _ (coreHandle_party scfg kn₁ i x s₁))
      (runsAs_pure _ c _ (coreHandle_party scfg kn₂ i x c)) fun _ => ?_
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact bind_pure_kernel μ c _
    · simp only [hi, ite_false]
      exact hin x
  · exact kstepH_of_runsAs (fun s => (coreHandle scfg kn₁ (.inr (.inl y))).run s)
      (fun s => (coreHandle scfg kn₂ (.inr (.inl y))).run s) μ c (pure ())
      (fun s₁ _ => PMF.pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), s₁))
          (fun _ => PMF.pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), c)) id
      (fun s₁ _ => runsAs_pure _ s₁ _ (coreHandle_adv scfg kn₁ y s₁))
      (runsAs_pure _ c _ (coreHandle_adv scfg kn₂ y c)) fun _ => bind_pure_kernel μ c _
  · cases nq with
    | deliver i => exact netAct_kstep scfg kn₁ kn₂ μ c _ (fun s₁ h => hcall s₁ h _) (hnet _)
    | read i => exact netAct_kstep scfg kn₁ kn₂ μ c _ (fun s₁ h => hcall s₁ h _) (hnet _)
    | inject i m => exact netAct_kstep scfg kn₁ kn₂ μ c _ (fun s₁ h => hcall s₁ h _) (hnet _)
    | ro q =>
      cases q with
      | mainQuery =>
        refine kstepH_of_runsAs (fun s => (coreHandle scfg kn₁ (.inr (.inr (.ro .mainQuery)))).run
            s)
          (fun s => (coreHandle scfg kn₂ (.inr (.inr (.ro .mainQuery)))).run s) μ c
          (ProbOracleComp.query
            (spec := HashPorts P (Empty ⊕ RLend P (.inr (.inr (.ro .mainQuery)))))
            (.inl (mainGateOp P c.T Function.Embedding.inr)))
          (fun s₁ _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s₁))
              (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), c)) id
          (fun s₁ hs₁ => runsAs_query _ s₁ _ _ ?_)
          (runsAs_query _ c _ _ (coreHandle_main scfg kn₂ c)) fun _ => bind_pure_kernel μ c _
        rw [coreHandle_main, hT s₁ hs₁]
      | bindQuery =>
        exact kstepH_of_runsAs (fun s => (coreHandle scfg kn₁ (.inr (.inr (.ro .bindQuery)))).run s)
          (fun s => (coreHandle scfg kn₂ (.inr (.inr (.ro .bindQuery)))).run s) μ c
          (callQuery (V := Empty ⊕ RLend P (.inr (.inr (.ro .bindQuery)))) Function.Embedding.inr)
          (fun s₁ _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s₁))
              (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), c)) id
          (fun s₁ _ => runsAs_query _ s₁ _ _ (coreHandle_bind scfg kn₁ s₁))
          (runsAs_query _ c _ _ (coreHandle_bind scfg kn₂ c)) fun _ => bind_pure_kernel μ c _

/-- **The `keep` hypothesis of `coreHandle`, at every port.** -/
theorem coreHandle_kkeep (kn : Knobs) (Inv : Core P → Prop) (c : Core P) (hc : Inv c)
    (hin : ∀ x : BatchInput P, Inv (inputCore x c).2)
    (hnet : ∀ nq a, ∀ x ∈ (netStepC scfg kn c nq a).eval.support, Inv x.2) (q : RIdx P) :
    KKeepH (fun s => (coreHandle scfg kn q).run s) Inv c := by
  rcases q with ⟨i, x⟩ | y | nq
  · refine kkeepH_of_runsAs (fun s => (coreHandle scfg kn (.inl (i, x))).run s) Inv c (pure ())
      (fun _ => PMF.pure (if i = 0 then (none, c) else inputCore x c)) id
      (runsAs_pure _ c _ (coreHandle_party scfg kn i x c)) fun _ z hz => ?_
    rw [PMF.mem_support_pure_iff] at hz
    subst hz
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact hc
    · simp only [hi, ite_false]
      exact hin x
  · refine kkeepH_of_runsAs (fun s => (coreHandle scfg kn (.inr (.inl y))).run s) Inv c (pure ())
      (fun _ => PMF.pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), c)) id
          (runsAs_pure _ c _ (coreHandle_adv scfg kn y c))
      fun _ z hz => ?_
    rw [PMF.mem_support_pure_iff] at hz
    exact hz ▸ hc
  · cases nq with
    | deliver i => exact netAct_kkeep scfg kn Inv c _ (hnet _)
    | read i => exact netAct_kkeep scfg kn Inv c _ (hnet _)
    | inject i m => exact netAct_kkeep scfg kn Inv c _ (hnet _)
    | ro q =>
      cases q with
      | mainQuery =>
        refine kkeepH_of_runsAs (fun s => (coreHandle scfg kn (.inr (.inr (.ro .mainQuery)))).run s)
          Inv c _ (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), c))
              id
          (runsAs_query _ c _ _ (coreHandle_main scfg kn c)) fun _ z hz => ?_
        rw [PMF.mem_support_pure_iff] at hz
        exact hz ▸ hc
      | bindQuery =>
        refine kkeepH_of_runsAs (fun s => (coreHandle scfg kn (.inr (.inr (.ro .bindQuery)))).run s)
          Inv c _ (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), c))
              id
          (runsAs_query _ c _ _ (coreHandle_bind scfg kn c)) fun _ z hz => ?_
        rw [PMF.mem_support_pure_iff] at hz
        exact hz ▸ hc

/-! #### The flat machine (the composite with `hashTable P`) -/

theorem flatCore_party (kn : Knobs) (i : Fin 2) (x : BatchInput P) (s : Core P × P.BindTable) :
    (flatCore P scfg kn (.inl (i, x))).run s =
      pure ((if i = 0 then (none, s.1) else inputCore x s.1).1,
        ((if i = 0 then (none, s.1) else inputCore x s.1).2, s.2)) := rfl

theorem flatCore_adv (kn : Knobs) (y : Fin 2 × BatchInput P) (s : Core P × P.BindTable) :
    (flatCore P scfg kn (.inr (.inl y))).run s =
      pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), s) := rfl

theorem flatCore_main (kn : Knobs) (s : Core P × P.BindTable) :
    (flatCore P scfg kn (.inr (.inr (.ro .mainQuery)))).run s =
      ProbOracleComp.query
        (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
          (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl (mainGateOp P s.1.T Function.Embedding.inr)) >>=
        fun _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s) := rfl

theorem flatCore_bind (kn : Knobs) (s : Core P × P.BindTable) :
    (flatCore P scfg kn (.inr (.inr (.ro .bindQuery)))).run s =
      ProbOracleComp.query
        (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
          (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl (bindGateOp P s.2 Function.Embedding.inr)) >>=
        fun _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s) := rfl


/-- The flat kernel: the kernel on the core, the packet hash kept. -/
noncomputable def flatK (μ : Core P → PMF (Core P)) (s : Core P × P.BindTable) :
    PMF (Core P × P.BindTable) :=
  (μ s.1).map fun c => (c, s.2)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem mem_flatK {μ : Core P → PMF (Core P)} {s s₁ : Core P × P.BindTable}
    (h : s₁ ∈ (flatK μ s).support) : s₁ = (s₁.1, s.2) ∧ s₁.1 ∈ (μ s.1).support := by
  obtain ⟨c₁, hc₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨rfl, hc₁⟩

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- A kernel identity on the core lifts to the flat kernel. -/
theorem flatK_lift {ρ β : Type} (μ : Core P → PMF (Core P)) (c : Core P) (Hb : P.BindTable)
    (f : ρ → β) (G₁ : Core P → PMF (ρ × Core P)) (G₂ : PMF (ρ × Core P))
    (h : (μ c).bind G₁ = G₂.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)) :
    (flatK μ (c, Hb)).bind (fun s₁ => (G₁ s₁.1).map fun r => (f r.1, (r.2, s₁.2))) =
      (G₂.map fun r => (f r.1, (r.2, Hb))).bind
        fun y => (flatK μ y.2).map fun s₁ => (y.1, s₁) := by
  have h' := congrArg (PMF.map fun r : ρ × Core P => (f r.1, (r.2, Hb))) h
  rw [PMF.map_bind, PMF.map_bind] at h'
  rw [flatK, PMF.bind_map, PMF.bind_map]
  simp only [flatK, Function.comp_def, PMF.map_comp] at h' ⊢
  exact h'


omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- A flat network activation at a kernel step, for any handler of the flat net shape: the hash
call `call`, answered by the table, then the step `S₁`/`S₂` (`emb` embeds the network reply). -/
theorem flatNet_kstep {ι : Type} {spec : ι → Type} {β : Type}
    (h₁ h₂ : Core P × P.BindTable → ProbOracleComp spec (β × (Core P × P.BindTable)))
    (emb : NetR P → β) (call : Core P → HCall P)
    (S₁ S₂ : Core P → HAns P → ProbComp (NetR P × Core P))
    (μ : Core P → PMF (Core P)) (c : Core P) (Hb : P.BindTable)
    (e₁ : ∀ s, h₁ s = (fun r => (emb r.1, (r.2, s.2))) <$>
      ProbOracleComp.sample (S₁ s.1 (tableAns s.2 (call s.1))))
    (e₂ : ∀ s, h₂ s = (fun r => (emb r.1, (r.2, s.2))) <$>
      ProbOracleComp.sample (S₂ s.1 (tableAns s.2 (call s.1))))
    (hcall : ∀ s₁ ∈ (μ c).support, call s₁ = call c)
    (hnet : ∀ a, (μ c).bind (fun s₁ => (S₁ s₁ a).eval) =
      (S₂ c a).eval.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)) :
    KStepH h₁ h₂ (flatK μ) (c, Hb) := by
  have r2 := runsAs_mapSample h₂ (c, Hb) (fun r => (emb r.1, (r.2, Hb)))
    (S₂ c (tableAns Hb (call c))) (e₂ (c, Hb))
  have e' : ∀ s₁ ∈ (flatK μ (c, Hb)).support, h₁ s₁ = (fun r => (emb r.1, (r.2, s₁.2))) <$>
      ProbOracleComp.sample (S₁ s₁.1 (tableAns Hb (call c))) := by
    intro s₁ hs₁
    obtain ⟨h2, h1⟩ := mem_flatK hs₁
    obtain ⟨c₁, Hb'⟩ := s₁
    obtain rfl : Hb' = Hb := congrArg Prod.snd h2
    rw [e₁, hcall _ h1]
  have hG : ∀ _ : Unit, (flatK μ (c, Hb)).bind (fun s₁ =>
      (S₁ s₁.1 (tableAns Hb (call c))).eval.map fun r => (emb r.1, (r.2, s₁.2))) =
      ((S₂ c (tableAns Hb (call c))).eval.map fun r => (emb r.1, (r.2, Hb))).bind
        fun y => (flatK μ y.2).map fun s₁ => (y.1, s₁) := fun _ =>
    flatK_lift μ c Hb emb (fun s₁ => (S₁ s₁ (tableAns Hb (call c))).eval)
      (S₂ c (tableAns Hb (call c))).eval (hnet _)
  exact kstepH_of_runsAs h₁ h₂ (flatK μ) (c, Hb) _ _ _ _
    (fun s₁ hs₁ => runsAs_mapSample h₁ s₁ _ _ (e' s₁ hs₁)) r2 hG

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The `keep` hypothesis at a flat network activation. -/
theorem flatNet_kkeep {ι : Type} {spec : ι → Type} {β : Type}
    (h : Core P × P.BindTable → ProbOracleComp spec (β × (Core P × P.BindTable)))
    (emb : NetR P → β) (call : Core P → HCall P) (S : Core P → HAns P → ProbComp (NetR P × Core P))
    (Inv : Core P → Prop) (s : Core P × P.BindTable)
    (e : ∀ s, h s = (fun r => (emb r.1, (r.2, s.2))) <$>
      ProbOracleComp.sample (S s.1 (tableAns s.2 (call s.1))))
    (hnet : ∀ a, ∀ x ∈ (S s.1 a).eval.support, Inv x.2) :
    KKeepH h (fun s => Inv s.1) s := by
  have r := runsAs_mapSample h s (fun r => (emb r.1, (r.2, s.2)))
    (S s.1 (tableAns s.2 (call s.1))) (e s)
  refine kkeepH_of_runsAs h _ s _ _ _ r fun _ z hz => ?_
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact hnet _ r hr

/-- **A kernel step of the flat machine `SFlat`, at every port**: the `step` hypothesis of
`QMachine.run_eq_of_kernel` for `SFlat kn₁ cfg₁` and `SFlat kn₂ cfg₂` with the kernel `flatK μ`,
from the same identities on the core as `coreHandle_kstep`. -/
theorem flatCore_kstep (kn₁ kn₂ : Knobs) (μ : Core P → PMF (Core P)) (s : Core P × P.BindTable)
    (hT : ∀ s₁ ∈ (μ s.1).support, s₁.T = s.1.T)
    (hcall : ∀ s₁ ∈ (μ s.1).support, ∀ nq, netCall s₁ nq = netCall s.1 nq)
    (hin : ∀ x : BatchInput P,
      (μ s.1).bind (fun s₁ => PMF.pure (inputCore x s₁)) =
        (PMF.pure (inputCore x s.1)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (hnet : ∀ nq a, (μ s.1).bind (fun s₁ => (netStepC scfg kn₁ s₁ nq a).eval) =
      (netStepC scfg kn₂ s.1 nq a).eval.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (q : RIdx P) :
    KStepH (fun s => (flatCore P scfg kn₁ q).run s) (fun s => (flatCore P scfg kn₂ q).run s)
      (flatK μ) s := by
  obtain ⟨c, Hb⟩ := s
  rcases q with ⟨i, x⟩ | y | nq
  · refine kstepH_of_runsAs (fun s => (flatCore P scfg kn₁ (.inl (i, x))).run s)
      (fun s => (flatCore P scfg kn₂ (.inl (i, x))).run s) (flatK μ) (c, Hb) (pure ())
      (fun s₁ _ => PMF.pure ((if i = 0 then (none, s₁.1) else inputCore x s₁.1).1,
        ((if i = 0 then (none, s₁.1) else inputCore x s₁.1).2, s₁.2)))
      (fun _ => PMF.pure ((if i = 0 then (none, c) else inputCore x c).1,
        ((if i = 0 then (none, c) else inputCore x c).2, Hb))) id
      (fun s₁ _ => runsAs_pure _ s₁ _ (flatCore_party scfg kn₁ i x s₁))
      (runsAs_pure _ _ _ (flatCore_party scfg kn₂ i x (c, Hb))) fun _ => ?_
    have h0 : (μ c).bind (fun s₁ => PMF.pure (if i = 0 then (none, s₁) else inputCore x s₁)) =
        (PMF.pure (if i = 0 then (none, c) else inputCore x c)).bind
          fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
      by_cases hi : i = 0
      · simp only [hi, ite_true]
        exact bind_pure_kernel μ c _
      · simp only [hi, ite_false]
        exact hin x
    have := flatK_lift μ c Hb id _ _ h0
    simp only [PMF.pure_map, id] at this
    exact this
  · exact kstepH_of_runsAs (fun s => (flatCore P scfg kn₁ (.inr (.inl y))).run s)
      (fun s => (flatCore P scfg kn₂ (.inr (.inl y))).run s) (flatK μ) (c, Hb) (pure ())
      (fun s₁ _ => PMF.pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), s₁))
      (fun _ => PMF.pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), (c, Hb))) id
      (fun s₁ _ => runsAs_pure _ s₁ _ (flatCore_adv scfg kn₁ y s₁))
      (runsAs_pure _ _ _ (flatCore_adv scfg kn₂ y _)) fun _ => bind_pure_kernel _ _ _
  · cases nq with
    | deliver i =>
      exact flatNet_kstep _ _ Sum.inr (fun c => netCall c (.deliver i))
          (fun c => netStepC scfg kn₁ c (.deliver i))
        (fun c => netStepC scfg kn₂ c (.deliver i)) μ c Hb (fun _ => rfl) (fun _ => rfl)
        (fun s₁ h => hcall s₁ h _) (hnet _)
    | read i =>
      exact flatNet_kstep _ _ Sum.inr (fun c => netCall c (.read i))
          (fun c => netStepC scfg kn₁ c (.read i))
        (fun c => netStepC scfg kn₂ c (.read i)) μ c Hb (fun _ => rfl) (fun _ => rfl)
        (fun s₁ h => hcall s₁ h _) (hnet _)
    | inject i m =>
      exact flatNet_kstep _ _ Sum.inr (fun c => netCall c (.inject i m))
          (fun c => netStepC scfg kn₁ c (.inject i m))
        (fun c => netStepC scfg kn₂ c (.inject i m)) μ c Hb (fun _ => rfl) (fun _ => rfl)
        (fun s₁ h => hcall s₁ h _) (hnet _)
    | ro q =>
      cases q with
      | mainQuery =>
        refine kstepH_of_runsAs
          (fun s => (flatCore P scfg kn₁ (.inr (.inr (.ro .mainQuery)))).run s)
          (fun s => (flatCore P scfg kn₂ (.inr (.inr (.ro .mainQuery)))).run s) (flatK μ) (c, Hb)
          (ProbOracleComp.query
            (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .mainQuery))))
              (fun _ : Empty => Empty) OracleSpec.empty)
            (.inl (mainGateOp P c.T Function.Embedding.inr)))
          (fun s₁ _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s₁))
          (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), (c, Hb)))
          id (fun s₁ hs₁ => runsAs_query _ s₁ _ _ ?_)
          (runsAs_query _ _ _ _ (flatCore_main scfg kn₂ _)) fun _ => bind_pure_kernel _ _ _
        rw [flatCore_main, hT _ (mem_flatK hs₁).2]
      | bindQuery =>
        refine kstepH_of_runsAs
          (fun s => (flatCore P scfg kn₁ (.inr (.inr (.ro .bindQuery)))).run s)
          (fun s => (flatCore P scfg kn₂ (.inr (.inr (.ro .bindQuery)))).run s) (flatK μ) (c, Hb)
          (ProbOracleComp.query
            (spec := QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr (.ro .bindQuery))))
              (fun _ : Empty => Empty) OracleSpec.empty)
            (.inl (bindGateOp P Hb Function.Embedding.inr)))
          (fun s₁ _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s₁))
          (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), (c, Hb)))
          id (fun s₁ hs₁ => runsAs_query _ s₁ _ _ ?_)
          (runsAs_query _ _ _ _ (flatCore_bind scfg kn₂ _)) fun _ => bind_pure_kernel _ _ _
        have h2 : s₁.2 = Hb := congrArg Prod.snd (mem_flatK hs₁).1
        rw [flatCore_bind, h2]

/-- **The `keep` hypothesis of the flat machine, at every port**, for an invariant of the core. -/
theorem flatCore_kkeep (kn : Knobs) (Inv : Core P → Prop) (s : Core P × P.BindTable)
    (hc : Inv s.1) (hin : ∀ x : BatchInput P, Inv (inputCore x s.1).2)
    (hnet : ∀ nq a, ∀ x ∈ (netStepC scfg kn s.1 nq a).eval.support, Inv x.2) (q : RIdx P) :
    KKeepH (fun s => (flatCore P scfg kn q).run s) (fun s => Inv s.1) s := by
  rcases q with ⟨i, x⟩ | y | nq
  · refine kkeepH_of_runsAs (fun s => (flatCore P scfg kn (.inl (i, x))).run s) _ s (pure ())
      (fun _ => PMF.pure ((if i = 0 then (none, s.1) else inputCore x s.1).1,
        ((if i = 0 then (none, s.1) else inputCore x s.1).2, s.2))) id
      (runsAs_pure _ s _ (flatCore_party scfg kn i x s)) fun _ z hz => ?_
    rw [PMF.mem_support_pure_iff] at hz
    subst hz
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact hc
    · simp only [hi, ite_false]
      exact hin x
  · refine kkeepH_of_runsAs (fun s => (flatCore P scfg kn (.inr (.inl y))).run s) _ s (pure ())
      (fun _ => PMF.pure ((Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P)), s)) id
      (runsAs_pure _ s _ (flatCore_adv scfg kn y s)) fun _ z hz => ?_
    rw [PMF.mem_support_pure_iff] at hz
    exact hz ▸ hc
  · cases nq with
    | deliver i =>
      exact flatNet_kkeep _ Sum.inr (fun c => netCall c (.deliver i))
          (fun c => netStepC scfg kn c (.deliver i)) Inv s
        (fun _ => rfl) (hnet _)
    | read i =>
      exact flatNet_kkeep _ Sum.inr (fun c => netCall c (.read i))
          (fun c => netStepC scfg kn c (.read i)) Inv s
        (fun _ => rfl) (hnet _)
    | inject i m =>
      exact flatNet_kkeep _ Sum.inr (fun c => netCall c (.inject i m))
          (fun c => netStepC scfg kn c (.inject i m)) Inv s
        (fun _ => rfl) (hnet _)
    | ro q =>
      cases q with
      | mainQuery =>
        refine kkeepH_of_runsAs
          (fun s => (flatCore P scfg kn (.inr (.inr (.ro .mainQuery)))).run s)
          _ s _ (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s))
          id (runsAs_query _ s _ _ (flatCore_main scfg kn s)) fun _ z hz => ?_
        rw [PMF.mem_support_pure_iff] at hz
        exact hz ▸ hc
      | bindQuery =>
        refine kkeepH_of_runsAs
          (fun s => (flatCore P scfg kn (.inr (.inr (.ro .bindQuery)))).run s)
          _ s _ (fun _ => PMF.pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s))
          id (runsAs_query _ s _ _ (flatCore_bind scfg kn s)) fun _ z hz => ?_
        rw [PMF.mem_support_pure_iff] at hz
        exact hz ▸ hc
end Ports
end EchoOT.BatchOTq.Sender.Back
