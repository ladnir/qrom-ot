module

public import EchoOT.BatchOTq.Sender.Inv.Reach
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RaiseOnce

/-!
# The raise points of step 6

On the lazy configurations (`refresh`, `vLazy`, `bLazy`: `h5L`, `h6`, `h7`), with the invariant
`LInv` of `Reach.lean`:

* `flag₁` is raised only at flight 3 (`front3`), after the extraction `e` and the draw of the fresh
  slice `v` (`drawSlice .lazy`), on the event `ZeroAt ∨ SepAt` at `refreshT ρ T v` and `e`;
  it is armed at phases `start`, `wait2`. The decision re-raises it, a no-op on `LInv`.
* `flag₂` is raised only at the decision, after the read value `y` and the draw of `(b, ab)`
  (`drawBAb`), on the event `RankAt` at the opening `f4`; it is armed before the decision.

These are G1's `RaisesOnce` (`flag₁_raisesOnce`, `flag₂_raisesOnce`), with the probability of the
events as hypotheses in the form worker (f) proves (`hδ₁`, `hδ₂`: for every value of the rest).

## Main results

* `flag₁_raisesOnce`, `flag₂_raisesOnce`.
* `step6_bad_le`: the bad event `flag₁ ∨ flag₂` of step 6 has probability at most `δ₁ + δ₂` in
  `(SFix kn cfg).comp H`, for every closed `H`, every `kn`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Inv

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto

open scoped ENNReal NNReal

variable {P : Params}

/-! ### Flags along quiet steps -/

theorem Quiet.flag₁ {c c' : Core P} (h : Quiet c c') : c'.flag₁ = c.flag₁ := by
  rcases h with h | ⟨-, rfl⟩ | ⟨c₀, lab, o, h₀, -, rfl⟩
  · exact h.flag₁
  · rfl
  · exact h₀.flag₁

theorem Quiet.flag₂ {c c' : Core P} (h : Quiet c c') : c'.flag₂ = c.flag₂ := by
  rcases h with h | ⟨-, rfl⟩ | ⟨c₀, lab, o, h₀, -, rfl⟩
  · exact h.flag₂
  · rfl
  · exact h₀.flag₂

/-- `flag₁` is armed before flight 3. -/
def Armed₁ (c : Core P) : Prop :=
  c.phase = .start ∨ c.phase = .wait2

/-- `flag₂` is armed before the decision. -/
def Armed₂ (c : Core P) : Prop :=
  isPre c.phase = true

theorem Quiet.armed₁ {c c' : Core P} (h : Quiet c c') (ha : Armed₁ c') : Armed₁ c := by
  rcases h with h | ⟨hph, rfl⟩ | ⟨c₀, lab, o, h₀, -, rfl⟩
  · unfold Armed₁ at ha ⊢
    rwa [h.phase] at ha
  · exact Or.inl hph
  · rcases ha with ha | ha <;> cases ha

theorem Quiet.armed₂ {c c' : Core P} (h : Quiet c c') (ha : Armed₂ c') : Armed₂ c := by
  rcases h with h | ⟨hph, rfl⟩ | ⟨c₀, lab, o, h₀, -, rfl⟩
  · unfold Armed₂ at ha ⊢
    rwa [h.phase] at ha
  · unfold Armed₂
    rw [hph]
    rfl
  · cases ha

theorem not_armed₁_of_not_pre {c : Core P} (hp : isPre c.phase = false) : ¬Armed₁ c := by
  rintro (h | h) <;> rw [h] at hp <;> simp [isPre] at hp

/-! ### The draws of the raise points -/

variable (P) in
/-- The draw of `(b, ab)` at the decision of the lazy configurations. -/
noncomputable def drawBAb [Nonempty P.OutSeed] : ProbComp ((P.Row → ZMod 2) × P.OutSeed) :=
  ProbComp.uniform (P.Row → ZMod 2) >>= fun b => ProbComp.uniform P.OutSeed >>= fun ab => pure
      (b, ab)

/-- The possible results of a sample followed by a reply. -/
theorem sample_reply_support {V ρ : Type} (F : ProbComp (NetR P × Core P)) (w : NetR P → ρ)
    (x : ρ × Core P)
    (hx : x ∈ OracleComp.support (ProbOracleComp.sample (spec := HashPorts P V) F >>= fun r =>
      pure (w r.1, r.2))) :
    ∃ r ∈ OracleComp.support F, x.2 = r.2 := by
  obtain ⟨r, hr', hr⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  rw [mem_support_pure' hr]
  exact ⟨r, mem_support_sample' hr', rfl⟩

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (kn : Knobs) (cfg : HybCfg)

/-- **`flag₁` raises once** (G1's `RaisesOnce`), on the lazy configurations: at flight 3, after
the extraction `e` and the draw of `v`, on `ZeroAt ∨ SepAt` at `refreshT ρ T v` and `e`. -/
theorem flag₁_raisesOnce (hr : cfg.refresh = true) (hv : cfg.vLazy = true) (hb : cfg.bLazy = true)
    (δ₁ : ℝ≥0∞)
    (hδ₁ : ∀ (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (e : Option P.Packet),
      (drawSlice (P := P) .lazy).eval.toOuterMeasure
        {v | ZeroAt (refreshT ρ T v) ρ k e ∨ SepAt (refreshT ρ T v) ρ k e} ≤ δ₁) :
    QMachine.RaisesOnce (SFix P keyS scfg kn cfg) LInv Armed₁ (fun c => c.flag₁ = true) δ₁ where
  init s hs := ⟨SFix_init_lazy keyS scfg kn cfg hr hv hb s hs, by
    obtain ⟨d, rfl⟩ := SFix_init_support keyS scfg kn cfg s hs
    simp [coreOf]⟩
  inv := SFix_preserves_lazy keyS scfg kn cfg
  step q s hs hf := by
    rcases coreHandle_cases scfg kn q s with ⟨hq, -⟩ | ⟨w, c₀, h, h₀, hph, -, he⟩ |
      ⟨w, c₀, h, f4, σ, h₀, hph, -, -, he⟩
    · refine Or.inl fun x hx => ⟨?_, (hq x hx).armed₁⟩
      rw [(hq x hx).flag₁]
      exact hf
    · -- Flight 3: the raise point.
      have hvS : c₀.vS = .lazy := h₀.vS.trans (hs.2.1 (Or.inr hph))
      refine Or.inr ⟨Or.inr hph, HAns P, Option P.Table, callH (.extract h),
        fun _ => drawSlice .lazy,
        fun a v => ZeroAt (refreshT c₀.ρ c₀.T v) c₀.ρ c₀.coins a.1 ∨
          SepAt (refreshT c₀.ρ c₀.T v) c₀.ρ c₀.coins a.1,
        fun a v => pure (w (some (.f3 c₀.ρ)), front3Post c₀ h a.1 v), ?_, fun a => hδ₁ _ _ _ _, ?_⟩
      · show (coreHandle scfg kn q).run s = _
        rw [he]
        simp only [front3_eq, hvS, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
            bind_assoc,
          pure_bind]
        rfl
      · intro a v y hy
        rw [mem_support_pure' hy]
        refine ⟨fun ha => ?_, fun hy' => ?_⟩
        · rcases ha with ha | ha <;> cases ha
        · simp only [front3Post, Bool.or_eq_true, decide_eq_true_eq] at hy'
          rcases hy' with hy' | hy'
          · exact absurd (h₀.flag₁ ▸ hy') hf
          · exact hy'
    · -- The decision: the re-raise is a no-op.
      refine Or.inl fun x hx => ?_
      change x ∈ OracleComp.support ((coreHandle scfg kn q).run s) at hx
      rw [he] at hx
      obtain ⟨y, b, ab, ph, o, fi, hx', hp⟩ := decision_shape_support scfg kn c₀ h f4 σ w x hx
      have hph₀ : c₀.phase = .wait4 h := h₀.phase.trans hph
      refine ⟨?_, fun ha => absurd ha (by rw [hx']; exact not_armed₁_of_not_pre hp)⟩
      rw [hx']
      show ¬(decCore c₀ h f4 y b ab).flag₁ = true
      rw [decCore_flag₁ (hs.1.calm h₀) hph₀, h₀.flag₁]
      exact hf

/-- **`flag₂` raises once** (G1's `RaisesOnce`), on the lazy configurations: at the decision,
after the read value and the draw of `(b, ab)`, on `RankAt` at the opening. -/
theorem flag₂_raisesOnce (hr : cfg.refresh = true) (hv : cfg.vLazy = true) (hb : cfg.bLazy = true)
    (δ₂ : ℝ≥0∞)
    (hδ₂ : ∀ (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4),
      (drawBAb P).eval.toOuterMeasure {y | RankAt T ρ k y.1 y.2 (some f4)} ≤ δ₂) :
    QMachine.RaisesOnce (SFix P keyS scfg kn cfg) LInv Armed₂ (fun c => c.flag₂ = true) δ₂ where
  init s hs := ⟨SFix_init_lazy keyS scfg kn cfg hr hv hb s hs, by
    obtain ⟨d, rfl⟩ := SFix_init_support keyS scfg kn cfg s hs
    simp [coreOf]⟩
  inv := SFix_preserves_lazy keyS scfg kn cfg
  step q s hs hf := by
    rcases coreHandle_cases scfg kn q s with ⟨hq, -⟩ | ⟨w, c₀, h, h₀, hph, -, he⟩ |
      ⟨w, c₀, h, f4, σ, h₀, hph, -, -, he⟩
    · refine Or.inl fun x hx => ⟨?_, (hq x hx).armed₂⟩
      rw [(hq x hx).flag₂]
      exact hf
    · -- Flight 3: `flag₂` is untouched.
      refine Or.inl fun x hx => ?_
      change x ∈ OracleComp.support ((coreHandle scfg kn q).run s) at hx
      rw [he] at hx
      obtain ⟨e, v, hx'⟩ := front3_shape_support c₀ h w x hx
      refine ⟨?_, fun _ => by unfold Armed₂; rw [hph]; rfl⟩
      rw [hx']
      show ¬c₀.flag₂ = true
      rw [h₀.flag₂]
      exact hf
    · -- The decision: the raise point.
      have hpre : isPre s.phase = true := by rw [hph]; rfl
      have hb₀ : c₀.b = none ∧ c₀.ab = none := by
        rw [h₀.b.1, h₀.b.2]
        exact hs.2.2 hpre
      refine Or.inr ⟨hpre, HAns P, (P.Row → ZMod 2) × P.OutSeed, callH (.read f4.1),
        fun _ => drawBAb P, fun _ y => RankAt c₀.T c₀.ρ c₀.coins y.1 y.2 (some f4),
        fun a y => ProbOracleComp.sample (decRest scfg kn c₀ h f4 σ a.2 y.1 y.2) >>= fun r =>
          pure (w r.1, r.2), ?_, fun _ => hδ₂ _ _ _ _, ?_⟩
      · show (coreHandle scfg kn q).run s = _
        rw [he]
        simp only [decision_eq, hb₀.1, hb₀.2, drawOpt, drawBAb, ProbOracleComp.sample_bind,
          ProbOracleComp.sample_pure, bind_assoc, pure_bind]
        rfl
      · intro a y z hz
        obtain ⟨r, hr, hzr⟩ := sample_reply_support _ w z hz
        obtain ⟨ph, o, fi, hr', hp⟩ := decRest_support scfg kn c₀ h f4 σ a.2 y.1 y.2 r hr
        rw [hzr, hr']
        refine ⟨fun ha => ?_, fun hz' => ?_⟩
        · unfold Armed₂ at ha
          rw [hp] at ha
          cases ha
        · change (decCore c₀ h f4 a.2 y.1 y.2).flag₂ = true at hz'
          simp only [decCore, Bool.or_eq_true, decide_eq_true_eq] at hz'
          rcases hz' with hz' | hz'
          · exact absurd (h₀.flag₂ ▸ hz') hf
          · exact hz'

section Run

variable {OP : Type} [Wires OP] {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The bad event of step 6** (`flag₁ ∨ flag₂`) has probability at most `δ₁ + δ₂` in
`(SFix kn cfg).comp H`, for every closed `H` and every `kn`, on the lazy configurations, given
worker (f)'s bounds `hδ₁` (flight 3, every `T`, `ρ`, coins, `e`) and `hδ₂` (the decision, every
`T`, `ρ`, coins, opening). -/
theorem step6_bad_le (hr : cfg.refresh = true) (hv : cfg.vLazy = true) (hb : cfg.bLazy = true)
    (δ₁ δ₂ : ℝ≥0)
    (hδ₁ : ∀ (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (e : Option P.Packet),
      (drawSlice (P := P) .lazy).eval.toOuterMeasure
        {v | ZeroAt (refreshT ρ T v) ρ k e ∨ SepAt (refreshT ρ T v) ρ k e} ≤ δ₁)
    (hδ₂ : ∀ (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4),
      (drawBAb P).eval.toOuterMeasure {y | RankAt T ρ k y.1 y.2 (some f4)} ≤ δ₂)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) Bool)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.succProbability ((((SFix P keyS scfg kn cfg).comp H).runState Z ρ).map fun x =>
      decide (x.2.1.flag₁ = true ∨ x.2.1.flag₂ = true)) ≤ δ₁ + δ₂ := by
  have h := QMachine.succProbability_comp_bad_le (SFix P keyS scfg kn cfg) H
    (Finset.univ : Finset Bool)
    (fun _ => LInv) (fun i => cond i Armed₁ Armed₂)
    (fun i c => cond i (c.flag₁ = true) (c.flag₂ = true)) (fun i => cond i δ₁ δ₂)
    (fun i _ => by
      cases i
      · exact flag₂_raisesOnce keyS scfg kn cfg hr hv hb _ hδ₂
      · exact flag₁_raisesOnce keyS scfg kn cfg hr hv hb _ hδ₁)
    (fun c => c.flag₁ = true ∨ c.flag₂ = true)
    (fun s hs => by
      rcases hs with hs | hs
      · exact ⟨true, Finset.mem_univ _, hs⟩
      · exact ⟨false, Finset.mem_univ _, hs⟩) Z ρ
  rw [Fintype.sum_bool] at h
  exact h

end Run

end Machine

end EchoOT.BatchOTq.Sender.Inv
