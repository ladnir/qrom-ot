module

public import QromOT.Security.Sender.Outer
public import QromOT.Security.Sender.Energy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# Pilots: the layout of `SOuter₀` supports the three tools of the chain

* **(a) An oracle step** (step 2's shape, `QMachine.abs_sub_run_withInit_le`): the main-table gate
  of `SFlat kn cfg`, from the related state families of the refresh pair (`RefreshRel`: on the
  side without refresh the slice of `ρ` is already overwritten by `v`, on the side with refresh
  the slot holds `eager v`), is coupled with energy constant `2` and one query, with the
  postcondition `HandlerCoupled.Post RefreshRel` (`pilot_refresh_mainGate`).
* **(b) Identical until `mark`** (step 5's shape, `QMachine.IdenticalUntilBad.agree`): at the
  decision, the activations with `consistent := false` and `consistent := true` are one program
  (the read, then the shared back end) until `mark` is raised (`pilot_consistent_agree`), from the
  two facts `decision_consistent_eq` (no new mark: the decisions are equal) and `decision_marks`
  (a new mark: every outcome is marked).
* **(c) A lazy coin** (step 6a's shape, `QMachine.run_eq_of_kernel`): at the flight-3 activation,
  the eager slice drawn uniformly is the lazy slice (`front3_lazy`).
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### (a) The main-table gate in the refresh step -/

section Refresh

/-- The core on the side without refresh, at the seed `ρ`: the slice of `ρ` is already
overwritten by `v`, no refresh is pending. -/
def refreshA (c : Core P) (v : P.Table) (ρ : P.Seed) : Core P :=
  { c with ρ := ρ, T := (P.seedSlice ρ).piecewise v c.T, vS := .off }

/-- The core on the side with refresh, at the seed `ρ`: the slot holds `v`. -/
def refreshB (c : Core P) (v : P.Table) (ρ : P.Seed) : Core P :=
  { c with ρ := ρ, vS := .eager v }

/-- **The relation of the refresh pair before the refresh** (steps 2 and 10): one core `c`, before
flight 3, with the seed as the nonce, on the two sides as `refreshA` and `refreshB`, and one packet
hash. -/
def RefreshRel (sA sB : P.Seed → Core P × P.BindTable) : Prop :=
  ∃ (c : Core P) (v : P.Table) (Hb : P.BindTable), (c.phase = .start ∨ c.phase = .wait2) ∧
    (∀ ρ, sA ρ = (refreshA c v ρ, Hb)) ∧ ∀ ρ, sB ρ = (refreshB c v ρ, Hb)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- The main-table port of the routed interface. -/
abbrev mainPort : RIdx P := .inr (.inr (.ro .mainQuery))

/-- **Pilot (a)**: the main-table gate of the refresh pair is coupled, with energy constant `2` and
one query, and keeps `RefreshRel`. -/
theorem pilot_refresh_mainGate (kn : Knobs) (cfg : HybCfg) (sA sB : P.Seed → Core P × P.BindTable)
    (h : RefreshRel sA sB) :
    GatesCoupled 2 (HandlerCoupled.Post RefreshRel) 1
      (fun ρ => ((SFlat P keyS scfg kn cfg).handle mainPort).run (sA ρ))
      (fun ρ => ((SFlat P keyS scfg kn cfg).handle mainPort).run (sB ρ)) := by
  obtain ⟨c, v, Hb, hph, hA, hB⟩ := h
  simp only [hA, hB]
  exact GatesCoupled.query (q := 0) Function.Embedding.inr
    (fun ρ => xorGate (mainFun P ((P.seedSlice ρ).piecewise v c.T))) (xorGate (mainFun P c.T))
    (fun ρ _ => pure ((Sum.inr none : RSpec P mainPort), (refreshA c v ρ, Hb)))
    (fun ρ _ => pure ((Sum.inr none : RSpec P mainPort), (refreshB c v ρ, Hb)))
    (mainEnergy_seed c.T v)
    (GatesCoupled.ret _ _ (Or.inl ⟨⟨(Sum.inr none : RSpec P mainPort), fun _ => ⟨rfl, rfl⟩⟩,
      ⟨c, v, Hb, hph, fun _ => rfl, fun _ => rfl⟩⟩))

end Refresh

/-! ### (b) The consistency switch, identical until `mark` -/

section Consistent

/-- Without a new mark, the honest checks do not depend on the consistency requirement. -/
theorem honestState_consistent (T : P.Table) (rc : RecvCoins P) (e : Option P.Packet)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) (hm : ¬ (y = h ∧ e ≠ some f4.1)) :
    honestState T rc false e (some h) (some f4) y = honestState T rc true e (some h) (some f4) y :=
        by
  by_cases hy : y = h
  · have he : e = some f4.1 := by
      by_contra hne
      exact hm ⟨hy, hne⟩
    simp [honestState, he]
  · simp [honestState, hy]

/-- Without a new mark, the simulator's acceptance does not depend on the consistency
requirement. -/
theorem simAccept_consistent (T : P.Table) (s : SimCoins P) (e : Option P.Packet) (h : P.Flight2)
    (f4 : P.Flight4) (y : BitVec P.wb) (hm : ¬ (y = h ∧ e ≠ some f4.1)) :
    simAccept T s false e (some h) (some f4) y = simAccept T s true e (some h) (some f4) y := by
  by_cases hy : y = h
  · have he : e = some f4.1 := by
      by_contra hne
      exact hm ⟨hy, hne⟩
    simp [simAccept, he]
  · simp [simAccept, hy]

variable [Nonempty P.OutSeed] (scfg : SimConfig P)

omit [Nonempty P.OutSeed] in
/-- Without a new mark, the honest back end does not depend on the consistency requirement. -/
theorem honestDecide_consistent (c₁ : Core P) (rc : RecvCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) (e : Option P.Packet) (he : c₁.eS = e)
    (hm : ¬ (y = h ∧ e ≠ some f4.1)) :
    honestDecide c₁ rc false h f4 σ y = honestDecide c₁ rc true h f4 σ y := by
  subst he
  unfold honestDecide
  rw [honestState_consistent _ _ _ h f4 y hm]

omit [Nonempty P.OutSeed] in
/-- Without a new mark, the simulator's back end does not depend on the consistency
requirement. -/
theorem simDecide_consistent (c₁ : Core P) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (y : BitVec P.wb) (e : Option P.Packet) (he : c₁.eS = e) (hm : ¬ (y = h ∧ e ≠ some f4.1)) :
    simDecide scfg c₁ s false h f4 y = simDecide scfg c₁ s true h f4 y := by
  subst he
  unfold simDecide
  rw [simAccept_consistent _ _ _ h f4 y hm]

/-- **No new mark**: the decisions with and without the consistency requirement are equal. -/
theorem decision_consistent_eq (bk : BackKind) (c : Core P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) (hm : ¬ (y = h ∧ c.eS ≠ some f4.1)) :
    decision scfg ⟨bk, false⟩ c h f4 σ y = decision scfg ⟨bk, true⟩ c h f4 σ y := by
  unfold decision
  refine congrArg _ (funext fun b => congrArg _ (funext fun ab => ?_))
  rcases bk with _ | _ | _ <;> dsimp only
  all_goals
    try rw [honestDecide_consistent (e := c.eS) (hm := hm)]
    try rw [simDecide_consistent (e := c.eS) (hm := hm)]
  all_goals rfl

omit [Nonempty P.OutSeed] in
/-- Setting `mark` on a core already marked changes nothing. -/
theorem Core.with_mark_of_mark (c : Core P) (h : c.mark = true) : { c with mark := true } = c := by
  cases c
  simp_all

/-- Mark every outcome of a step. -/
def markAll {α : Type} (r : α × Core P) : α × Core P := (r.1, { r.2 with mark := true })

omit [Nonempty P.OutSeed] in
/-- The honest back end keeps the mark of its core. -/
theorem honestDecide_mark (c₁ : Core P) (hc : c₁.mark = true) (rc : RecvCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    markAll (honestDecide c₁ rc cons h f4 σ y) = honestDecide c₁ rc cons h f4 σ y := by
  unfold honestDecide markAll
  split
  · split
    · simp [hc]
    · simp [Core.with_mark_of_mark _ hc]
  · simp [hc]

omit [Nonempty P.OutSeed] in
/-- The simulator's back end keeps the mark of its core. -/
theorem simDecide_mark (c₁ : Core P) (hc : c₁.mark = true) (s : SimCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) :
    markAll <$> simDecide scfg c₁ s cons h f4 y = simDecide scfg c₁ s cons h f4 y := by
  unfold simDecide
  split
  · simp [markAll, hc]
  · simp [markAll, hc]

/-- **A new mark**: every outcome of the decision is marked. -/
theorem decision_marks (kn : Knobs) (c : Core P) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice)
    (y : BitVec P.wb) (hm : y = h ∧ c.eS ≠ some f4.1) :
    markAll <$> decision scfg kn c h f4 σ y = decision scfg kn c h f4 σ y := by
  have hdec : decide (y = h ∧ c.eS ≠ some f4.1) = true := decide_eq_true hm
  simp only [decision, map_bind]
  refine congrArg _ (funext fun b => congrArg _ (funext fun ab => ?_))
  rcases kn with ⟨bk, cons⟩
  cases bk
  · simp only [map_pure]
    exact congrArg pure (honestDecide_mark _ (by simp [hdec]) _ _ _ _ _ _)
  · simp only
    split
    · exact simDecide_mark scfg _ (by simp [hdec]) _ _ _ _ _
    · simp only [map_pure]
      exact congrArg pure (honestDecide_mark _ (by simp [hdec]) _ _ _ _ _ _)
  · exact simDecide_mark scfg _ (by simp [hdec]) _ _ _ _ _

variable [Nonempty P.Table]

/-- The port of the corrupted sender's flight 4. -/
abbrev f4Port (f4 : P.Flight4) : RIdx P := .inr (.inr (.inject 0 (.f4 f4)))

/-- The bad event of steps 5 and 8. -/
def Marked (c : Core P) : Prop := c.mark = true

open Classical in
/-- **Pilot (b)**: at the decision (flight 4 injected at `wait4 h`, with the choice `σ` given),
the activations with and without the consistency requirement are one program until `mark`: the
read at the opening, then, if no new mark, the shared decision, and otherwise the two decisions,
whose outcomes are all marked. This is `QMachine.IdenticalUntilBad.agree` at this port. -/
theorem pilot_consistent_agree (bk : BackKind) (c : Core P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (hph : c.phase = .wait4 h) (hσ : c.σ = some σ) (hc : ¬ Marked c) :
    ∃ (γ : Type) (p : ProbOracleComp (HashPorts P (Empty ⊕ RLend P (f4Port f4)))
        ((RSpec P (f4Port f4) × {t : Core P // ¬ Marked t}) ⊕ γ))
      (b₁ b₂ : γ → ProbOracleComp (HashPorts P (Empty ⊕ RLend P (f4Port f4)))
        (RSpec P (f4Port f4) × {t : Core P // Marked t})),
      (coreHandle scfg ⟨bk, false⟩ (f4Port f4)).run c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val))
          (fun g => (fun y => (y.1, y.2.val)) <$> b₁ g) ∧
      (coreHandle scfg ⟨bk, true⟩ (f4Port f4)).run c =
        p >>= Sum.elim (fun x => pure (x.1, x.2.val))
          (fun g => (fun y => (y.1, y.2.val)) <$> b₂ g) := by
  -- The core after the injection.
  set c' : Core P := { c with sOut := some (.f4 f4) } with hc'
  -- The decision activation: the read, then the decision.
  have hrun : ∀ kn : Knobs, (coreHandle scfg kn (f4Port f4)).run c =
      callRead (V := Empty ⊕ RLend P (f4Port f4)) f4.1 >>= fun y =>
        ProbOracleComp.sample (decision scfg kn c' h f4 σ y) >>= fun r =>
          pure (.inr r.1, r.2) := by
    intro kn
    obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
    simp only at hph hσ
    subst hph hσ
    simp only [coreHandle, netAct, netCall, recvCall, callH, netStepC, recvStep, StateT.run,
      ite_true, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    rfl
  -- The split of an outcome that is not newly marked.
  let split : RSpec P (f4Port f4) × Core P → ProbOracleComp
      (HashPorts P (Empty ⊕ RLend P (f4Port f4)))
      ((RSpec P (f4Port f4) × {t : Core P // ¬ Marked t}) ⊕
        (BitVec P.wb ⊕ (RSpec P (f4Port f4) × {t : Core P // Marked t}))) := fun r =>
    if hr : Marked r.2 then pure (.inr (.inr (r.1, ⟨r.2, hr⟩)))
    else pure (.inl (r.1, ⟨r.2, hr⟩))
  refine ⟨BitVec P.wb ⊕ (RSpec P (f4Port f4) × {t : Core P // Marked t}),
    callRead f4.1 >>= fun y =>
      if hm : y = h ∧ c'.eS ≠ some f4.1 then pure (.inr (.inl y))
      else ProbOracleComp.sample (decision scfg ⟨bk, false⟩ c' h f4 σ y) >>= fun r =>
        split (.inr r.1, r.2),
    Sum.elim (fun y => (fun r : NetR P × Core P => ((Sum.inr r.1 : RSpec P (f4Port f4)),
        (⟨{ r.2 with mark := true }, rfl⟩ : {t : Core P // Marked t}))) <$>
      ProbOracleComp.sample (decision scfg ⟨bk, false⟩ c' h f4 σ y)) pure,
    Sum.elim (fun y => (fun r : NetR P × Core P => ((Sum.inr r.1 : RSpec P (f4Port f4)),
        (⟨{ r.2 with mark := true }, rfl⟩ : {t : Core P // Marked t}))) <$>
      ProbOracleComp.sample (decision scfg ⟨bk, true⟩ c' h f4 σ y)) pure, ?_, ?_⟩
  all_goals
    rw [hrun, bind_assoc]
    refine congrArg _ (funext fun y => ?_)
    by_cases hm : y = h ∧ c'.eS ≠ some f4.1
    · rw [dite_eq_left hm]
      first
        | conv_lhs => rw [← decision_marks scfg ⟨bk, false⟩ c' h f4 σ y hm]
        | conv_lhs => rw [← decision_marks scfg ⟨bk, true⟩ c' h f4 σ y hm]
      rw [ProbOracleComp.sample_map]
      erw [pure_bind]
      simp only [Sum.elim_inr, Sum.elim_inl]
      erw [map_bind_eq_bind, map_map_eq_bind]
      rfl
    · simp only [hm, dite_false, bind_assoc]
      rw [decision_consistent_eq scfg bk c' h f4 σ y hm]
      refine congrArg _ (funext fun r => ?_)
      by_cases hr : Marked r.2
      · rw [show split (.inr r.1, r.2) = pure (.inr (.inr (.inr r.1, ⟨r.2, hr⟩))) from dite_eq_left
          hr]
        rfl
      · rw [show split (.inr r.1, r.2) = pure (.inl (.inr r.1, ⟨r.2, hr⟩)) from dite_eq_right hr]
        rfl

end Consistent

/-! ### (c) The lazy slice at flight 3 -/

section Lazy

variable [Nonempty P.Table]

/-- **Pilot (c)**: at the flight-3 activation, the slice drawn uniformly at `init` (`eager v`) and
the slice drawn at the activation (`lazy`) give the same step: the kernel identity of step 6a for
`v`. After the activation the slot is `off` on both sides. -/
theorem front3_lazy (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    (do
      let v ← ProbComp.uniform P.Table
      front3 { c with vS := .eager v } h e) = front3 { c with vS := .lazy } h e := by
  simp only [front3, drawSlice, pure_bind, bind_map_left]
  rfl

/-- The flight-3 activation leaves the slot `off`. -/
theorem front3_vS (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    ∀ r ∈ (front3 c h e).eval.support, r.2.vS = .off := by
  intro r hr
  simp only [front3, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

end Lazy

end QromOT.BatchOTq.Sender
