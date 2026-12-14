module

public import QromOT.Security.Sender.Inv.Steps
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-!
# The reachable cores of `SFix kn cfg`

The invariant `SInv` of the core, preserved by every activation of `coreHandle scfg kn` against
every answer of the imports, and true at the initial core of every configuration:

* `cut`: at phase `wait4 h`, `cut = some (h, e)` for some `e`;
* `flag₁`: at phase `wait4 h`, `flag₁` already includes `ZeroAt ∨ SepAt` at the current
  `(T, ρ, coins, e_S)`, so the re-raise at the decision is a no-op (`decCore_flag₁`);
* `pre`: before the decision, `dec = none` and `mark = false`;
* `mark`: `mark = true` only with `cut = some (h, e)`, `dec = some (f4, y)`, `y = h` and
  `e ≠ some f4.1`, so `mark` is computed with the cut's digest (`decCore_mark`).

For the lazy configurations (`refresh`, `vLazy`, `bLazy`) also `LazyV` (`vS = lazy` before flight 3)
and `LazyB` (`b`, `ab` undrawn before the decision).

## Main results

* `SFix_preserves`, `SFix_init`: the hypotheses of G2 for `SFix kn cfg`.
* `reach_SInv`: `SInv` on the support of `((SFix kn cfg).comp H).runState Z ρ`, every closed `H`.
* `reach_cut`, `reach_mark`, `reach_flag₁`: the facts S2 reads off it.
* `decCore_flag₁`, `decCore_mark`: the decision's re-raise of `flag₁` is a no-op, and its `mark` is
  computed with the cut's digest, on cores with `SInv` at phase `wait4 h`.
* `reach_LInv`: `SInv ∧ LazyV ∧ LazyB` on reachable cores of the lazy configurations.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Inv

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The invariant -/

/-- **The invariant of the reachable cores.** -/
structure SInv (c : Core P) : Prop where
  /-- At phase `wait4 h`, the cut record carries the digest `h`. -/
  cut : ∀ h, c.phase = .wait4 h → ∃ e, c.cut = some (h, e)
  /-- At phase `wait4 h`, `flag₁` already includes `ZeroAt ∨ SepAt` at the current state. -/
  flag₁ : ∀ h, c.phase = .wait4 h →
    (ZeroAt c.T c.ρ c.coins c.eS ∨ SepAt c.T c.ρ c.coins c.eS) → c.flag₁ = true
  /-- Before the decision there is no decision record and no mark. -/
  pre : isPre c.phase = true → c.dec = none ∧ c.mark = false
  /-- The mark is a valid digest `y = h` of the cut read at an opening other than `e_S`. -/
  mark : c.mark = true →
    ∃ h e f4 y, c.cut = some (h, e) ∧ c.dec = some (f4, y) ∧ y = h ∧ e ≠ some f4.1

/-- The fresh slice is drawn at flight 3 (lazy configurations): `vS = lazy` before flight 3. -/
def LazyV (c : Core P) : Prop :=
  c.phase = .start ∨ c.phase = .wait2 → c.vS = .lazy

/-- `b` and `ab` are drawn at the decision (lazy configurations): undrawn before it. -/
def LazyB (c : Core P) : Prop :=
  isPre c.phase = true → c.b = none ∧ c.ab = none

/-- The invariant of the lazy configurations. -/
def LInv (c : Core P) : Prop :=
  SInv c ∧ LazyV c ∧ LazyB c

/-! ### The decision on cores with the invariant -/

theorem eS_of_cut {c : Core P} {h : P.Flight2} {e : Option P.Packet} (hc : c.cut = some (h, e)) :
    c.eS = e := by
  unfold Core.eS
  rw [hc]

theorem Calm.eS {c c₀ : Core P} (hc : Calm c c₀) : c₀.eS = c.eS := by
  obtain ⟨σ, s, rfl⟩ := hc
  rfl

/-- **The re-raise of `flag₁` at the decision is a no-op** on a core with `SInv` at `wait4 h`. -/
theorem decCore_flag₁ {c : Core P} (hc : SInv c) {h : P.Flight2} (hph : c.phase = .wait4 h)
    (f4 : P.Flight4) (y : BitVec P.wb) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    (decCore c h f4 y b ab).flag₁ = c.flag₁ := by
  by_cases hz : ZeroAt c.T c.ρ c.coins c.eS ∨ SepAt c.T c.ρ c.coins c.eS
  · simp [decCore, hc.flag₁ h hph hz]
  · simp [decCore, hz]

/-- **`mark` at the decision is computed with the cut's digest**: on a core with `SInv` at
`wait4 h`, `cut = some (h, e)` and the new `mark` is `y = h ∧ e ≠ some f4.1`. -/
theorem decCore_mark {c : Core P} (hc : SInv c) {h : P.Flight2} (hph : c.phase = .wait4 h)
    (f4 : P.Flight4) (y : BitVec P.wb) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    ∃ e, c.cut = some (h, e) ∧
      (decCore c h f4 y b ab).mark = decide (y = h ∧ e ≠ some f4.1) := by
  obtain ⟨e, he⟩ := hc.cut h hph
  have hm : c.mark = false := (hc.pre (by rw [hph]; rfl)).2
  refine ⟨e, he, ?_⟩
  simp only [decCore, hm, Bool.false_or, eS_of_cut he]

/-! ### Preservation -/

theorem SInv.calm {c c' : Core P} (hc : SInv c) (h : Calm c c') : SInv c' := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨hc.cut, hc.flag₁, hc.pre, hc.mark⟩

theorem LazyV.calm {c c' : Core P} (hc : LazyV c) (h : Calm c c') : LazyV c' := by
  obtain ⟨σ, s, rfl⟩ := h
  exact hc

theorem LazyB.calm {c c' : Core P} (hc : LazyB c) (h : Calm c c') : LazyB c' := by
  obtain ⟨σ, s, rfl⟩ := h
  exact hc

theorem Calm.phase {c c' : Core P} (h : Calm c c') : c'.phase = c.phase := by
  obtain ⟨σ, s, rfl⟩ := h
  rfl

theorem Calm.flag₁ {c c' : Core P} (h : Calm c c') : c'.flag₁ = c.flag₁ := by
  obtain ⟨σ, s, rfl⟩ := h
  rfl

theorem Calm.flag₂ {c c' : Core P} (h : Calm c c') : c'.flag₂ = c.flag₂ := by
  obtain ⟨σ, s, rfl⟩ := h
  rfl

theorem Calm.vS {c c' : Core P} (h : Calm c c') : c'.vS = c.vS := by
  obtain ⟨σ, s, rfl⟩ := h
  rfl

theorem Calm.b {c c' : Core P} (h : Calm c c') : c'.b = c.b ∧ c'.ab = c.ab := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem SInv.calm_pre {c c' : Core P} (hc : SInv c) (h : Calm c c') (hp : isPre c.phase = true) :
    c'.dec = none ∧ c'.mark = false := by
  obtain ⟨σ, s, rfl⟩ := h
  exact hc.pre hp

theorem isPre_of_wait4 {ph : RPhase P} {h : P.Flight2} (hph : ph = .wait4 h) : isPre ph = true := by
  rw [hph]
  rfl

theorem SInv.quiet {c c' : Core P} (hc : SInv c) (h : Quiet c c') : SInv c' := by
  rcases h with h | ⟨hph, rfl⟩ | ⟨c₀, lab, o, h₀, hph, rfl⟩
  · exact hc.calm h
  · have hpre := hc.pre (by rw [hph]; rfl)
    refine ⟨(fun h' hp => nomatch hp), (fun h' hp => nomatch hp), fun _ => hpre, hc.mark⟩
  · have h₀' := hc.calm h₀
    refine ⟨(fun h' hp => nomatch hp), (fun h' hp => nomatch hp),
        (fun hp => absurd hp (by simp [isPre])), h₀'.mark⟩

theorem SInv.step {c c' : Core P} (hc : SInv c) (h : Step c c') : SInv c' := by
  rcases h with h | ⟨c₀, h, e, v, h₀, hph, rfl⟩ | ⟨c₀, h, f4, y, b, ab, ph, o, fi, h₀, hph, rfl, hp⟩
  · exact hc.quiet h
  · -- Flight 3.
    have hpre := hc.calm_pre h₀ (by rw [hph]; rfl)
    refine ⟨fun h' hp => ?_, fun h' hp hz => ?_, fun _ => hpre, fun hm => ?_⟩
    · cases hp
      exact ⟨e, rfl⟩
    · cases hp
      have he : (front3Post c₀ h e v).eS = e := rfl
      rw [he] at hz
      simp only [front3Post, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr hz
    · have : (front3Post c₀ h e v).mark = c₀.mark := rfl
      rw [this, hpre.2] at hm
      exact absurd hm Bool.false_ne_true
  · -- The decision.
    have h₀' := hc.calm h₀
    have hph₀ : c₀.phase = .wait4 h := h₀.phase.trans hph
    refine ⟨fun h' hp' => ?_, fun h' hp' => ?_, fun hp' => ?_, fun hm => ?_⟩
    · exact absurd (isPre_of_wait4 hp') (by simp [hp])
    · exact absurd (isPre_of_wait4 hp') (by simp [hp])
    · exact absurd hp' (by simp [hp])
    · obtain ⟨e, he, hmark⟩ := decCore_mark h₀' hph₀ f4 y b ab
      have hm' : (decCore c₀ h f4 y b ab).mark = true := hm
      rw [hmark, decide_eq_true_eq] at hm'
      exact ⟨h, e, f4, y, he, rfl, hm'.1, hm'.2⟩

theorem LazyV.step {c c' : Core P} (hc : LazyV c) (h : Step c c') : LazyV c' := by
  rcases h with (h | ⟨hph, rfl⟩ | ⟨c₀, lab, o, h₀, hph, rfl⟩) | ⟨c₀, h, e, v, h₀, hph, rfl⟩ |
    ⟨c₀, h, f4, y, b, ab, ph, o, fi, h₀, hph, rfl, hp⟩
  · exact hc.calm h
  · intro _
    exact hc (Or.inl hph)
  · rintro (hp | hp) <;> exact nomatch hp
  · rintro (hp | hp) <;> exact nomatch hp
  · rintro (hp' | hp')
    · have e : ph = _ := hp'; rw [e] at hp; simp [isPre] at hp
    · have e : ph = _ := hp'; rw [e] at hp; simp [isPre] at hp

theorem LazyB.step {c c' : Core P} (hc : LazyB c) (h : Step c c') : LazyB c' := by
  rcases h with (h | ⟨hph, rfl⟩ | ⟨c₀, lab, o, h₀, hph, rfl⟩) | ⟨c₀, h, e, v, h₀, hph, rfl⟩ |
    ⟨c₀, h, f4, y, b, ab, ph, o, fi, h₀, hph, rfl, hp⟩
  · exact hc.calm h
  · intro _
    exact hc (by rw [hph]; rfl)
  · intro hp
    exact nomatch hp
  · intro _
    exact (hc.calm h₀) (by rw [h₀.phase, hph]; rfl)
  · intro hp'
    exact absurd hp' (by simp [hp])

theorem LInv.step {c c' : Core P} (hc : LInv c) (h : Step c c') : LInv c' :=
  ⟨hc.1.step h, hc.2.1.step h, hc.2.2.step h⟩

/-! ### The machine -/

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (kn : Knobs) (cfg : HybCfg)

/-- The initial cores are `coreOf cfg d`. -/
theorem SFix_init_support (s : Core P) (hs : s ∈ (SFix P keyS scfg kn cfg).init.eval.support) :
    ∃ d, s = coreOf cfg d := by
  change s ∈ (ProbComp.eval (coreOf cfg <$> drawAll P keyS)).support at hs
  erw [ProbComp.eval_map, PMF.support_map] at hs
  obtain ⟨d, -, rfl⟩ := hs
  exact ⟨d, rfl⟩

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem coreOf_SInv (d : Draws P) : SInv (coreOf cfg d) :=
  ⟨(fun _ hp => by cases hp), (fun _ hp => by cases hp), (fun _ => ⟨rfl, rfl⟩), fun hm => by cases
      hm⟩

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem coreOf_LInv (hr : cfg.refresh = true) (hv : cfg.vLazy = true) (hb : cfg.bLazy = true)
    (d : Draws P) : LInv (coreOf cfg d) := by
  refine ⟨coreOf_SInv cfg d, fun _ => ?_, fun _ => ?_⟩
  · simp [coreOf, hr, hv]
  · simp [coreOf, hb]

/-- `SInv` holds at `init` (G2's `hinit`). -/
theorem SFix_init (s : Core P) (hs : s ∈ (SFix P keyS scfg kn cfg).init.eval.support) : SInv s := by
  obtain ⟨d, rfl⟩ := SFix_init_support keyS scfg kn cfg s hs
  exact coreOf_SInv cfg d

/-- `LInv` holds at `init` for the lazy configurations. -/
theorem SFix_init_lazy (hr : cfg.refresh = true) (hv : cfg.vLazy = true) (hb : cfg.bLazy = true)
    (s : Core P) (hs : s ∈ (SFix P keyS scfg kn cfg).init.eval.support) : LInv s := by
  obtain ⟨d, rfl⟩ := SFix_init_support keyS scfg kn cfg s hs
  exact coreOf_LInv cfg hr hv hb d

/-- **`SInv` is preserved** by every activation of `SFix kn cfg`, against every answer of the
imports (G2's `h`). -/
theorem SFix_preserves : QMachine.Preserves (SFix P keyS scfg kn cfg) SInv :=
  QMachine.Preserves.of_support fun q s hs x hx => hs.step (coreHandle_step scfg kn q s x hx)

/-- `LInv` is preserved by every activation of `SFix kn cfg`. -/
theorem SFix_preserves_lazy : QMachine.Preserves (SFix P keyS scfg kn cfg) LInv :=
  QMachine.Preserves.of_support fun q s hs x hx => hs.step (coreHandle_step scfg kn q s x hx)

section Run

variable {OP : Type} [Wires OP] {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
  {α : Type}

/-- **`SInv` on the reachable cores**, for every closed `H`. -/
theorem reach_SInv
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
        (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ (((SFix P keyS scfg kn cfg).comp H).runState Z ρ).support, SInv x.2.1 :=
  QMachine.runState_comp_support_inv (SFix P keyS scfg kn cfg) H SInv (SFix_init keyS scfg kn cfg)
    (SFix_preserves keyS scfg kn cfg) Z ρ

/-- **`cut` at the decision** (item 1): on reachable cores at phase `wait4 h`,
`cut = some (h, e)`. -/
theorem reach_cut
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
        (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (x) (hx : x ∈ (((SFix P keyS scfg kn cfg).comp H).runState Z ρ).support) (h : P.Flight2)
    (hph : x.2.1.phase = .wait4 h) : ∃ e, x.2.1.cut = some (h, e) :=
  (reach_SInv keyS scfg kn cfg H Z ρ x hx).cut h hph

/-- **`mark` on reachable cores** (item 1): `mark = true` only with `cut = some (h, e)`,
`dec = some (f4, y)`, `y = h` and `e ≠ some f4.1`; before the decision `mark = false` and
`dec = none`. -/
theorem reach_mark
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
        (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (x) (hx : x ∈ (((SFix P keyS scfg kn cfg).comp H).runState Z ρ).support) :
    (x.2.1.mark = true →
      ∃ h e f4 y, x.2.1.cut = some (h, e) ∧ x.2.1.dec = some (f4, y) ∧ y = h ∧ e ≠ some f4.1) ∧
    (isPre x.2.1.phase = true → x.2.1.dec = none ∧ x.2.1.mark = false) :=
  ⟨(reach_SInv keyS scfg kn cfg H Z ρ x hx).mark, (reach_SInv keyS scfg kn cfg H Z ρ x hx).pre⟩

/-- **The re-raise is a no-op** (item 2): on reachable cores at phase `wait4 h`, `flag₁` already
includes `ZeroAt ∨ SepAt` at the current `(T, ρ, coins, e_S)`. -/
theorem reach_flag₁
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
        (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (x) (hx : x ∈ (((SFix P keyS scfg kn cfg).comp H).runState Z ρ).support) (h : P.Flight2)
    (hph : x.2.1.phase = .wait4 h)
    (hz : ZeroAt x.2.1.T x.2.1.ρ x.2.1.coins x.2.1.eS ∨ SepAt x.2.1.T x.2.1.ρ x.2.1.coins x.2.1.eS)
        :
    x.2.1.flag₁ = true :=
  (reach_SInv keyS scfg kn cfg H Z ρ x hx).flag₁ h hph hz

/-- `LInv` on the reachable cores of the lazy configurations, for every closed `H`. -/
theorem reach_LInv (hr : cfg.refresh = true) (hv : cfg.vLazy = true) (hb : cfg.bLazy = true)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
        (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ (((SFix P keyS scfg kn cfg).comp H).runState Z ρ).support, LInv x.2.1 :=
  QMachine.runState_comp_support_inv (SFix P keyS scfg kn cfg) H LInv
      (SFix_init_lazy keyS scfg kn cfg hr hv hb)
    (SFix_preserves_lazy keyS scfg kn cfg) Z ρ

end Run

end Machine

end QromOT.BatchOTq.Sender.Inv
