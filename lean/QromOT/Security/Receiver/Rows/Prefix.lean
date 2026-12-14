module

public import QromOT.Security.Receiver.Rows.Step
public import QromOT.Security.Receiver.Rows.Cut
public import QromOT.Security.Receiver.Freshness
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Step 4′, the prefix: the score's law is that of a program against `ro`

The expected potential `rowExp H i` of a rows world is an expectation of a function of
`(f1, T)`, the recorded flight 1 and the main table. This file shows that this pair has the law of
`(output, T)` of a program `preProg Y` run against the plain oracle `ro P`.

1. **Truncation (T3).** `f1` is written at the first `inject 1 (f1 m)` (`stopF1`) and never again,
   and `T` never changes (`keep_stop`, `keep_frozen`). By `QMachine.runState_map_obs_eq_untilCall`
   the pair has the same law after the run truncated at that call (`obs_eq_untilCall`).
2. **The prefix is classical bookkeeping beside `ro`.** Before that call, every activation of a
   rows world either stores `msgs`, records the receiver's last injected flight, or is a coherent
   query to `T` or to the bind table `K`. The simulator `Spre` does the bookkeeping and forwards
   the coherent queries to `ro`'s `mainQuery`/`bindQuery`; it calls no read port. The rows world and
   `Wcut = Spre.comp (ro P)` agree up to the stop, with the state map `preOf`
   (`runState_untilCall_map`; `pre_step`, `pre_keep`). The bind table `K` of the rows worlds is
   uniform at init and independent of `T` (`initR`), as `ro`'s `Hb` is (`Wcut_init`). It stays so
   up to flight 4, which comes after the stop.
3. **The composition is a program against `ro`.** `runState_comp` turns the run against
   `Spre.comp (ro P)` into a run of `preProg Y` against `ro P` (`obs_law`); `preProg Y` outputs
   `Spre`'s record.
4. **Budgets.** `preProg Y` calls no read port, and makes at most `Qm` main queries if `Y` does
   (`preProg_read`, `preProg_main`, by `isCostBounded_runFrom`).

`rowExp_eq` is the result: `rowExp H i` of every rows world is
`∑ (f1, T, Hb), roLaw (preProg Y) ρ' · potF H i (f1, T)`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Rows

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability QromOT.BatchOTq.Receiver.Bind
open scoped ENNReal

variable {P : Params}

/-! ### The stop -/

/-- The first flight 1 injected for the corrupted receiver. -/
def stopF1 : (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) → RSpec P q →
    Option P.Flight1
  | .inr (.inr (.inject i (.f1 m))), _ => if i = 1 then some m else none
  | _, _ => none

theorem stopF1_isSome {q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)}
    {r : RSpec P q} (h : (stopF1 q r).isSome) : ∃ m, q = .inr (.inr (.inject 1 (.f1 m))) := by
  rcases q with ⟨i, x⟩ | y | q
  · simp [stopF1] at h
  · simp [stopF1] at h
  · rcases q with i | i | ⟨i, m⟩ | c
    · simp [stopF1] at h
    · simp [stopF1] at h
    · cases m with
      | f1 m =>
        by_cases hi : i = 1
        · exact ⟨m, by rw [hi]⟩
        · simp [stopF1, hi] at h
      | _ => simp [stopF1] at h
    · simp [stopF1] at h

/-! ### The truncation (T3) -/

/-- The record and the table. -/
def obsR (s : RState P) : Option P.Flight1 × P.Table := (s.phase.f1?, s.T)

/-- The honest step keeps the record and the table once flight 1 is recorded. -/
theorem rStep_keep [Nonempty P.Offset] (s : RState P) (m : Flight P) (hs : s.phase.f1?.isSome)
    (hm : ∀ f1 ρ, s.phase = .wait3 f1 → m ≠ .f3 ρ) :
    (rStep s m).2.phase.f1? = s.phase.f1? ∧ (rStep s m).2.T = s.T := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph with
  | wait1 => simp [RPhase.f1?] at hs
  | wait3 f1 =>
    cases m with
    | f3 ρ => exact absurd rfl (hm f1 ρ rfl)
    | _ => exact ⟨rfl, rfl⟩
  | wait5 f1 f4 Δ =>
    have h := rStep_late ⟨c, msgs, .wait5 f1 f4 Δ, out, T, Hb, dig, rOut⟩ m trivial
    exact ⟨h.2.1, h.2.2⟩
  | done f1 Δ =>
    have h := rStep_late ⟨c, msgs, .done f1 Δ, out, T, Hb, dig, rOut⟩ m trivial
    exact ⟨h.2.1, h.2.2⟩

/-- An injected flight 1 is recorded, if none was. -/
theorem rStep_f1 (s : RState P) (f : P.Flight1) : (rStep s (.f1 f)).2.phase.f1?.isSome := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  cases ph <;> rfl

/-- Flight 4 keeps the record and the table. -/
theorem lazyF4_support [Nonempty P.Offset] (e0 : P.Row → P.EncCoins) (cts : CtSampler P)
    (s : RState P) (f1 : P.Flight1) (ρ : P.Seed) :
    ∀ y ∈ (lazyF4 e0 cts s f1 ρ).eval.support, y.2.phase.f1? = some f1 ∧ y.2.T = s.T := by
  intro y hy
  simp only [lazyF4, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hy
  exact ⟨rfl, rfl⟩

section Worlds

variable [Nonempty P.Offset] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The stopping call records a flight 1. -/
theorem keep_stop (R : Finset P.Row) (f : P.Flight1) (s : RState P) :
    KKeep (Wrows P encS R) (fun s' => s'.phase.f1?.isSome) (.inr (.inr (.inject 1 (.f1 f)))) s := by
  intro τ oracle t
  refine keep_sample (Wrows P encS R) _ _ s Sum.inr
    (rNetP (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R))) (.inject 1 (.f1 f)) s)
    ((Wrows_net encS R _ (fun c h => by cases h) s).trans (ProbOracleComp.sample_map _ _)) ?_
    oracle t
  have hm : ∀ f1 ρ, ({ s with rOut := some (.f1 f) } : RState P).phase = .wait3 f1 →
      Flight.f1 f ≠ .f3 ρ := fun _ _ _ h => by cases h
  change ∀ y ∈ (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R))
    { s with rOut := some (.f1 f) } (.f1 f)).eval.support, _
  rw [rSendWith_step _ _ _ hm]
  intro y hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  exact rStep_f1 _ f

/-- Once flight 1 is recorded, every activation keeps the record and the table. -/
theorem keep_frozen (R : Finset P.Row)
    (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) (s : RState P)
    (hs : s.phase.f1?.isSome) :
    KKeep (Wrows P encS R) (fun s' => s'.phase.f1?.isSome ∧ obsR s' = obsR s) q s := by
  intro τ oracle t
  rcases q with ⟨j, x⟩ | y | q
  · refine keep_pure (Wrows P encS R) _ (.inl (j, x)) s (rInput j x s).1 (rInput j x s).2 rfl ?_
      oracle t
    have hph : (rInput j x s).2.phase = s.phase ∧ (rInput j x s).2.T = s.T := by
      obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
      by_cases hj : j = 0
      · subst hj
        cases x <;> cases msgs <;> exact ⟨rfl, rfl⟩
      · simp [rInput, hj]
    refine ⟨by rw [hph.1]; exact hs, ?_⟩
    simp only [obsR, hph.1, hph.2]
  · exact keep_pure (Wrows P encS R) _ (.inr (.inl y)) s (Sum.inl none) s rfl ⟨hs, rfl⟩ oracle t
  · by_cases hq : ∃ c, q = .ro c
    · obtain ⟨c, rfl⟩ := hq
      rcases c with _ | _
      · exact keep_query (Wrows P encS R) _ (.inr (.inr (.ro .mainQuery))) s
          (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none) rfl ⟨hs, rfl⟩ oracle t
      · exact keep_query (Wrows P encS R) _ (.inr (.inr (.ro .bindQuery))) s
          (bindGateOp P s.Hb Function.Embedding.inr) (Sum.inr none) rfl ⟨hs, rfl⟩ oracle t
    · push Not at hq
      refine keep_sample (Wrows P encS R) _ (.inr (.inr q)) s Sum.inr
        (rNetP (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R))) q s)
        ((Wrows_net encS R q hq s).trans (ProbOracleComp.sample_map _ _)) ?_ oracle t
      rcases rNetP_cases q hq s with ⟨x, hx, h⟩ | ⟨s', m, hph, hT, h⟩
      · rw [h]
        intro y hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
        rw [hx]
        exact ⟨hs, rfl⟩
      · rw [h]
        have hs' : s'.phase.f1?.isSome := by rw [hph]; exact hs
        rcases f4_or s' m with ⟨f1, ρ, h3, rfl⟩ | hm
        · rw [rSendWith_f4 _ s' f1 ρ h3]
          intro y hy
          obtain ⟨h1, h2⟩ := lazyF4_support _ _ s' f1 ρ y hy
          have hf : s.phase.f1? = some f1 := by rw [← hph, h3]; rfl
          refine ⟨by rw [h1]; rfl, ?_⟩
          simp only [obsR, h1, h2, hT, hf]
        · rw [rSendWith_step _ s' m hm]
          intro y hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
          obtain ⟨h1, h2⟩ := rStep_keep s' m hs' hm
          refine ⟨by rw [h1]; exact hs', ?_⟩
          simp only [obsR, h1, h2, hph, hT]

/-- **T3 for the rows worlds**: the record and the table have the same law after the run
truncated at the first injected flight 1. -/
theorem obs_eq_untilCall (R : Finset P.Row) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((Wrows P encS R).runState Y ρ).map (fun x => obsR x.2) =
      ((Wrows P encS R).runState (OracleComp.untilCall (QMachine.portStop stopF1) Y) ρ).map
        (fun x => obsR x.2) :=
  QMachine.runState_map_obs_eq_untilCall _ stopF1 (fun s : RState P => s.phase.f1?.isSome) obsR
    (fun _ s _ oracle t x hx hst => by
      obtain ⟨f, rfl⟩ := stopF1_isSome hst
      exact keep_stop encS R f s oracle t x.1.1 x.1.2 x.2 hx)
    (fun q s hs _ oracle t x hx => keep_frozen encS R q s hs oracle t x.1.1 x.1.2 x.2 hx) Y ρ

end Worlds

/-! ### The prefix simulator -/

/-- The state of the prefix simulator: the corrupted receiver's last injected flight, the recorded
flight 1, and the digest coin. -/
structure PreState (P : Params) : Type where
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)
  /-- The recorded flight 1. -/
  first : Option P.Flight1
  /-- The digest coin. -/
  dig : BitVec P.wb

/-- The prefix's classical network calls: the bookkeeping of the rows worlds before flight 1. -/
def preC : NetQ P → PreState P → RoutedNetR (OTOutput P.Output) (NetR P) × PreState P
  | .deliver _, s => (.inr none, s)
  | .read i, s => (.inr (if i = 0 then none else s.rOut), s)
  | .inject i m, s =>
    if i = 0 then (.inr none, s)
    else match m with
      | .f1 f => (.inr (some (.f2 s.dig)), { s with rOut := some m, first := some f })
      | _ => (.inr none, { s with rOut := some m })
  | .ro _, s => (.inr none, s)

/-- The prefix's network activations: the coherent queries are forwarded to `ro`. -/
noncomputable def preNet : (q : NetQ P) → PreState P →
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (RO.lend P) (RO.reply P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × PreState P)
  | .ro c, s => do
    let _ ← ProbOracleComp.query (spec := QPorts (Empty ⊕ LN P (.ro c)) (RO.lend P) (RO.reply P))
      (.inr ⟨c.toPort P, Function.Embedding.inr⟩)
    return (.inr none, s)
  | .deliver i, s => pure (preC (.deliver i) s)
  | .read i, s => pure (preC (.read i) s)
  | .inject i m, s => pure (preC (.inject i m) s)

variable (P) in
/-- **The prefix simulator**: a classical machine over `ro`'s ports with the routed interface. It
keeps the bookkeeping of the rows worlds before flight 1, records the first injected flight 1,
answers it with the digest coin, and forwards the coherent queries to `ro`. It calls no read port.
-/
noncomputable def Spre : QMachine Empty (RO.lend P) (RO.reply P) (RLend P) (RSpec P) where
  State := PreState P
  init := do
    let h ← ProbComp.uniform (BitVec P.wb)
    return ⟨none, none, h⟩
  handle
    | .inl _ => fun s => pure (none, s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr q) => fun s => preNet q s

variable (P) in
/-- The prefix simulator in front of the plain oracle. -/
noncomputable def Wcut [Nonempty P.Table] :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  (Spre P).comp (ro P)

/-- The state of `Wcut` that a state of a rows world stands for before flight 1. -/
def preOf (s : RState P) : PreState P × RO.State P :=
  (⟨s.rOut, s.phase.f1?, s.dig.getD 0⟩, (s.T, s.Hb))

/-- Before flight 1. -/
def PreInv (s : RState P) : Prop :=
  s.phase = .wait1 ∧ s.out = none ∧ s.dig.isSome ∧ ∀ f, s.rOut ≠ some (.f1 f)

/-- The party inputs answer `none` and change only `msgs`. -/
theorem rInput_frame (i : Fin 2) (x : BatchInput P) (s : RState P) :
    (rInput i x s).1 = none ∧ preOf (rInput i x s).2 = preOf s ∧
      (PreInv s → PreInv (rInput i x s).2) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  rcases fin_two_cases i with rfl | rfl
  · cases x <;> cases msgs <;> exact ⟨rfl, rfl, id⟩
  · exact ⟨rfl, rfl, id⟩

section Prog

variable {WZ : Type} [Wires WZ] {α : Type}

/-- **The prefix as a program against `ro`**: the program truncated at its first injected
flight 1, run against the hosted `Spre` from a fresh state, returning `Spre`'s record. -/
noncomputable def preProg (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) :
    ProbOracleComp (QPorts (WZ ⊕ Empty) (RO.lend P) (RO.reply P)) (Option P.Flight1) :=
  (fun z => z.2.first) <$> (ProbOracleComp.sample (Spre P).init >>= fun s =>
    ((Spre P).host WZ).runFrom (OracleComp.untilCall (QMachine.portStop stopF1) Y) s)

end Prog

section Agree

variable [Nonempty P.Offset] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The initial laws: the rows worlds' mapped by `preOf` is `Wcut`'s. In particular the bind table
`K` is uniform and independent of `T`, as `ro`'s `Hb`. -/
theorem Wcut_init : (Wcut P).init.eval = (initR P encS).eval.map preOf := by
  simp only [Wcut, Spre, ro, RO.init, initR, QMachine.comp, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, preOf, RPhase.f1?, Option.getD_some, PMF.bind_const]

theorem initR_PreInv : ∀ s ∈ (initR P encS).eval.support, PreInv s := by
  intro s hs
  simp only [initR, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hs
  exact ⟨rfl, rfl, rfl, fun f h => by cases h⟩

/-- **Before flight 1, a rows world is `Wcut`**, activation by activation, up to `preOf`. -/
theorem pre_step (R : Finset P.Row)
    (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) (s : RState P)
    (hs : PreInv s) :
    (fun x => (x.1, preOf x.2)) <$> ((Wrows P encS R).handle q).run s =
      ((Wcut P).handle q).run (preOf s) := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  obtain ⟨hph, hout, hdig, hr⟩ := hs
  simp only at hph hout hdig hr
  subst hph
  subst hout
  obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.1 hdig
  refine Eq.trans ?_ (QMachine.comp_handle_run_below (Spre P) (ro P) q (preOf _)).symm
  rcases q with ⟨i, x⟩ | y | q
  · obtain ⟨h1, h2, -⟩ := rInput_frame i x ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩
    have e : (fun x => (x.1, preOf x.2)) <$>
        (pure (rInput i x ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩) :
          ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inl (i, x)))
            (fun _ : Empty => Empty) OracleSpec.empty) _) =
        pure (none, preOf ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩) := by
      simp only [map_pure, h1, h2]
    exact e.trans rfl
  · rfl
  · rcases q with j | j | ⟨j, m⟩ | cq
    · rcases fin_two_cases j with rfl | rfl
      · rcases rOut with _ | m
        · rfl
        · cases m with
          | f1 f => exact absurd rfl (hr f)
          | _ => rfl
      · rfl
    · rfl
    · rcases fin_two_cases j with rfl | rfl
      · rfl
      · cases m <;> rfl
    · cases cq
      · simp only [StateT.run]
        rfl
      · simp only [StateT.run]
        rfl

/-- Before flight 1, every activation that does not stop stays before flight 1. -/
theorem pre_keep (R : Finset P.Row)
    (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) (s : RState P)
    (hs : PreInv s) {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts ((Empty ⊕ Empty) ⊕ RLend P q)
      (fun _ : Empty => Empty) OracleSpec.empty x)) (t : τ)
    (x : (RSpec P q × RState P) × τ)
    (hx : x ∈ (ProbOracleComp.runWith oracle (((Wrows P encS R).handle q).run s) t).support)
    (hst : stopF1 q x.1.1 = none) : PreInv x.1.2 := by
  obtain ⟨c, msgs, ph, out, T, Hb, dig, rOut⟩ := s
  obtain ⟨hph, hout, hdig, hr⟩ := hs
  simp only at hph hout hdig hr
  subst hph
  subst hout
  obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.1 hdig
  have hinv : PreInv (⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩ : RState P) :=
    ⟨rfl, rfl, rfl, hr⟩
  have hpure : ∀ z : NetR P × RState P, PreInv z.2 →
      ∀ y ∈ (pure z : ProbComp (NetR P × RState P)).eval.support, PreInv y.2 := by
    intro z hz y hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact hz
  suffices key : (∀ f, q ≠ .inr (.inr (.inject 1 (.f1 f)))) →
      KKeep (Wrows P encS R) PreInv q ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩ by
    refine key ?_ oracle t x.1.1 x.1.2 x.2 hx
    rintro f rfl
    simp [stopF1] at hst
  intro hq1
  rcases q with ⟨i, y⟩ | y | q
  · exact keep_pure (Wrows P encS R) PreInv (.inl (i, y)) _
      (rInput i y ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩).1
      (rInput i y ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩).2 rfl
      ((rInput_frame i y _).2.2 hinv)
  · exact keep_pure (Wrows P encS R) PreInv (.inr (.inl y)) _ (Sum.inl none)
      ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩ rfl hinv
  · by_cases hq : ∃ cq, q = .ro cq
    · obtain ⟨cq, rfl⟩ := hq
      rcases cq with _ | _
      · exact keep_query (Wrows P encS R) PreInv (.inr (.inr (.ro .mainQuery)))
          ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩ (mainGateOp P T Function.Embedding.inr)
          (Sum.inr none) rfl hinv
      · exact keep_query (Wrows P encS R) PreInv (.inr (.inr (.ro .bindQuery)))
          ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩ (bindGateOp P Hb Function.Embedding.inr)
          (Sum.inr none) rfl hinv
    · push Not at hq
      refine keep_sample (Wrows P encS R) PreInv (.inr (.inr q)) _ Sum.inr
        (rNetP (rSendWith (lazyF4 (encDflt encS) (rowsCts encS R))) q
          ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩)
        ((Wrows_net encS R q hq _).trans (ProbOracleComp.sample_map _ _)) ?_
      rcases q with j | j | ⟨j, m⟩ | cq
      · rcases fin_two_cases j with rfl | rfl
        · rcases rOut with _ | m
          · exact hpure (none, ⟨c, msgs, .wait1, none, T, Hb, some h, none⟩) hinv
          · cases m with
            | f1 f => exact absurd rfl (hr f)
            | _ => exact hpure (none, ⟨c, msgs, .wait1, none, T, Hb, some h, some _⟩) hinv
        · exact hpure (none, ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩) hinv
      · exact hpure (_, ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩) hinv
      · rcases fin_two_cases j with rfl | rfl
        · exact hpure (none, ⟨c, msgs, .wait1, none, T, Hb, some h, rOut⟩) hinv
        · cases m with
          | f1 f => exact absurd rfl (hq1 f)
          | _ =>
            exact hpure (none, ⟨c, msgs, .wait1, none, T, Hb, some h, some _⟩)
              ⟨rfl, rfl, rfl, fun f hf => by cases hf⟩
      · exact absurd rfl (hq cq)

/-- **The law of the record and the table** in a rows world is that of the output and the table of
`preProg Y` against `ro`. -/
theorem obs_law (R : Finset P.Row) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((Wrows P encS R).runState Y ρ).map (fun x => obsR x.2) =
      (Freshness.roLaw (preProg Y) (zeroExtend ρ (Wires.card Empty))).map
        (fun x => (x.1, x.2.1)) := by
  rw [obs_eq_untilCall encS R Y ρ]
  refine (PMF.map_comp (fun x : Option P.Flight1 × (Wrows P encS R).State => (x.1, preOf x.2)) _
    (fun x : Option P.Flight1 × (PreState P × RO.State P) => (x.2.1.first, x.2.2.1))).symm.trans ?_
  refine (congrArg (PMF.map _) (runState_untilCall_map (Wrows P encS R) (Wcut P) stopF1 PreInv
    preOf (Wcut_init encS) (initR_PreInv encS) (pre_step encS R)
    (fun q s hs _ oracle t x hx hst => pre_keep encS R q s hs oracle t x hx hst) Y ρ)).trans ?_
  refine (congrArg (PMF.map _) (runState_comp (Spre P) (ro P)
    (OracleComp.untilCall (QMachine.portStop stopF1) Y) ρ)).trans ?_
  simp only [Freshness.roLaw, preProg, runState_map]
  refine (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans ?_).symm
  rfl

end Agree

/-! ### Budgets -/

section Budgets

variable {WZ : Type}

/-- Every hosted activation of `Spre` makes at most one call, to the port `c.toPort` of `ro` for
the network call `ro c`. -/
theorem Spre_cost (k : RO.Port P → ℕ)
    (k' : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P) → ℕ)
    (hk : ∀ c, k (c.toPort P) ≤ k' (.inr (.inr (.ro c))))
    (q : QOp WZ ⊕ (Σ i : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P),
      RLend P i ↪ WZ)) (s : (Spre P).State) :
    OracleComp.IsCostBounded (portCost (LE := RO.lend P) k)
      ((((Spre P).host WZ).handle q).run s) (portCost (LE := RLend P) k' (.inr q)) := by
  rcases q with op | ⟨q, e⟩
  · rw [QMachine.host_handle_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).2
      ((OracleComp.IsCostBounded.query _).mono (le_of_eq rfl))
  · rw [QMachine.host_handle_inr]
    rcases q with ⟨i, x⟩ | y | q
    · rw [show ((Spre P).handle (.inl (i, x))).run s = pure (none, s) from rfl,
        ProbOracleComp.simulate_pure]
      exact .pure _ _
    · rw [show ((Spre P).handle (.inr (.inl y))).run s = pure (.inl none, s) from rfl,
        ProbOracleComp.simulate_pure]
      exact .pure _ _
    · by_cases hq : ∃ c, q = .ro c
      · obtain ⟨c, rfl⟩ := hq
        rw [show ((Spre P).handle (.inr (.inr (.ro c)))).run s =
            (ProbOracleComp.query (spec := QPorts (Empty ⊕ RLend P (.inr (.inr (.ro c))))
              (RO.lend P) (RO.reply P))
              (.inr ⟨c.toPort P, Function.Embedding.inr⟩) >>= fun _ => pure (.inr none, s)) from
                  rfl,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
        exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (hk c)
      · push Not at hq
        cases q with
        | ro c => exact absurd rfl (hq c)
        | _ => exact .pure _ _

variable {α : Type}

/-- `preProg Y` calls no read port. -/
theorem preProg_read (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) :
    OracleComp.IsCostBounded (portCost (Freshness.roReadCost P)) (preProg Y) 0 := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).2 ?_
  refine ((isCostBounded_sample (fun _ => rfl) _).bind fun s =>
    isCostBounded_runFrom ((Spre P).host WZ) (c := portCost (LE := RLend P) fun _ => 0)
      (fun _ => rfl) (Spre_cost _ _ (fun c => by cases c <;> exact le_rfl))
      ((OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => ?_) Y).untilCall _) s).mono
    (le_of_eq rfl)
  rcases q with n | op | ⟨i, e⟩ <;> rfl

/-- `preProg Y` makes at most `Qm` main queries if `Y` does. -/
theorem preProg_main (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm) :
    OracleComp.IsCostBounded (portCost (Freshness.roMainCost P)) (preProg Y) Qm := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).2 ?_
  refine ((isCostBounded_sample (fun _ => rfl) _).bind fun s =>
    isCostBounded_runFrom ((Spre P).host WZ) (c := portCost (LE := RLend P) (mainCost P))
      (fun _ => rfl) (Spre_cost _ _ (fun c => by cases c <;> exact le_rfl))
      (hY.untilCall _) s).mono (le_of_eq (Nat.zero_add _))

end Budgets

/-! ### The expected potential as an expectation over `ro` -/

theorem tsum_mul_map {β γ : Type} (μ : PMF β) (f : β → γ) (F : γ → ℝ≥0∞) :
    ∑' y, μ.map f y * F y = ∑' x, μ x * F (f x) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy
    simp [hy]

/-- The potential of row `i` as a function of the record and the table. -/
noncomputable def potF (H : RowHiding P) (i : P.Row) : Option P.Flight1 × P.Table → ℝ≥0∞
  | (some f1, T) => ENNReal.ofReal (score H T f1 i)
  | (none, _) => 0

theorem rowPot_eq [Nonempty P.Offset] (H : RowHiding P) (i : P.Row) (s : RState P) :
    rowPot H i s = potF H i (obsR s) := by
  unfold rowPot potF obsR
  cases s.phase.f1? <;> rfl

section Exp

variable [Nonempty P.Offset] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The expected potential is an expectation over `ro`**: for every rows world `R`, `rowExp H i`
is the expectation of `potF H i (f1, T)` over the joint law of the output `f1` of `preProg Y` and
the final state `(T, Hb)` of `ro`. -/
theorem rowExp_eq (H : RowHiding P) (i : P.Row) (R : Finset P.Row)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    rowExp H i ((Wrows P encS R).runState Y ρ) =
      (∑ x : Option P.Flight1 × RO.State P,
        Freshness.roLaw (preProg Y) (zeroExtend ρ (Wires.card Empty)) x *
          potF H i (x.1, x.2.1)).toReal := by
  have h1 : ∑' x : α × RState P, (Wrows P encS R).runState Y ρ x * rowPot H i x.2 =
      ∑' y, ((Wrows P encS R).runState Y ρ).map (fun x : α × RState P => obsR x.2) y *
        potF H i y :=
    (tsum_congr fun x : α × RState P => congrArg _ (rowPot_eq H i x.2)).trans
      (tsum_mul_map _ _ _).symm
  have h2 := congrArg (fun μ : PMF (Option P.Flight1 × P.Table) => ∑' y, μ y * potF H i y)
    (obs_law encS R Y ρ)
  have h3 : ∑' y, ((Freshness.roLaw (preProg Y) (zeroExtend ρ (Wires.card Empty))).map
        (fun x : Option P.Flight1 × RO.State P => (x.1, x.2.1))) y * potF H i y =
      ∑ x : Option P.Flight1 × RO.State P,
        Freshness.roLaw (preProg Y) (zeroExtend ρ (Wires.card Empty)) x *
          potF H i (x.1, x.2.1) :=
    (tsum_mul_map _ _ _).trans (tsum_fintype _)
  exact congrArg ENNReal.toReal ((h1.trans h2).trans h3)

end Exp

end QromOT.BatchOTq.Receiver.Rows
