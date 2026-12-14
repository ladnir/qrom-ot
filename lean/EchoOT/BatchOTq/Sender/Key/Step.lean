module

public import EchoOT.BatchOTq.Sender.Key.Ghost
public import EchoOT.BatchOTq.Common.SamplePi
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Step 3: the reduction `R0` against the two worlds of the key game

`(R0 P keyS scfg).comp ((KeyGame P keyS).right κ)` runs as `(SOuter h2).comp (hashTable P)` (uniform
opposite keys), and `(R0 P keyS scfg).comp ((KeyGame P keyS).left κ)` runs as
`(SOuter h3).comp (hashTable P)` (honest opposite keys), for every environment. Both are
`run_eq_of_rel` against the flat machine `SFlat` (`SOuter_comp_hashTable_run`), with the relation
"equal after `eraseS`" (`Key/Ghost.lean`): the reduction's state, before the challenge is fetched,
is related to the hybrid's initial state through `flatOf`.

* **Uniform keys.** The reduction's flat state is hybrid 2's initial core: the coupling is the
  reduction's initial law, its flat state beside it. The row setup `A` of the challenge, written
  over the table `T₀`, is a uniform table (`uniform_withSetup`, the vendored `setupSwap`).
* **Real keys.** Hybrid 3 writes the honest keys of both branches. The challenge's key `Pᵢ` is
  honest with fresh coins `kcᵢ`, and lands on the branch `bᵢ + 1` of row `i`: hybrid 3 with the key
  coins `relab b k kc` (branch `bᵢ` from `k`, the other from `kc`) programs the same cells as the
  reduction, and differs from it only in the erased fields (the opposite coins and the flags). The
  relabelled coins have the law of the key coins (`samplePi_relabel` in `Common/SamplePi.lean`,
  on the vendored `branchEquiv`).

## Main definitions

* `relab`, `core3`, `RelR`, `νUniform`, `νReal`.

## Main results

* `uniform_withSetup`, `keysOf_relab` (the branch indexing), `erase_core3`.
* `R0_comp_step`: the step of `run_eq_of_rel`, from `flatCore_erase` and `R0_comp_handle`.
* `R0_comp_run_eq`: `SFlat` at the knobs of hybrids 2 and 3 runs as `R0` composed with a key world,
  given a coupling of the initial laws related by `eraseS`.
* `R0_comp_right_run`, `R0_comp_left_run`: the two identifications.
* `step3S`: the gap of hybrids 2 and 3, in `SenderCase`'s composite, is `SenderCase`'s advantage
  term with `R0`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Key

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.CorruptSender EchoOT.BatchOTq.Sender
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT.CorruptSender.Proofs (branchEquiv setupSwap zmod2_prod zmod2_add_one_ne
  withSetup_setup)

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params}

/-- **The row setup written over a uniform table**: drawing the row setup `A` and a table `T`, the
table `T` with row setup `A` is a uniform table. -/
theorem uniform_withSetup [Nonempty P.RowPub] [Nonempty P.Table] {β : Type}
    (G : P.Table → PMF β) :
    (𝒰 (P.Row → P.RowPub)).bind (fun A =>
        (𝒰 P.Table).bind fun T => G (withSetup T A)) =
      (𝒰 P.Table).bind G :=
  Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv
    (setupSwap.trans (Equiv.prodComm _ _)) G

/-! ### Hybrid 3 on relabelled coins -/

/-- The key coins of hybrid 3 under the reduction: branch `bᵢ` from `k`, the other branch from the
challenge's coins `kc`. -/
def relab (b : P.Row → ZMod 2) (k : P.Row × ZMod 2 → P.KeyCoins) (kc : P.Row → P.KeyCoins) :
    P.Row × ZMod 2 → P.KeyCoins :=
  (branchEquiv b).symm (fun i => k (i, b i), kc)

/-- Hybrid 3's initial core; it does not read the uniform opposite keys. -/
def core3 (T v : P.Table) (n : FirstNonce P) (b : P.Row → ZMod 2) (k : P.Row × ZMod 2 → P.KeyCoins)
    (ρ : P.Seed) (ab : P.OutSeed) : Core P :=
  coreOf HybCfg.h3 ⟨T, v, n, b, k, fun i => P.pubKey (T.setup i) (k (i, 0)), ρ, ab⟩

theorem coreOf_h3 (T v : P.Table) (n : FirstNonce P) (b : P.Row → ZMod 2)
    (k : P.Row × ZMod 2 → P.KeyCoins) (K : P.Row → P.Key) (ρ : P.Seed) (ab : P.OutSeed) :
    coreOf HybCfg.h3 ⟨T, v, n, b, k, K, ρ, ab⟩ = core3 T v n b k ρ ab := rfl

/-- **The branch indexing.** The cells written by hybrid 3 with the relabelled coins are those of
the reduction: honest with the coins `k` on branch `bᵢ`, the challenge key `pubKey Aᵢ kcᵢ` on the
branch `bᵢ + 1`. -/
theorem keysOf_relab (T₀ : P.Table) (A : P.Row → P.RowPub) (b : P.Row → ZMod 2)
    (k : P.Row × ZMod 2 → P.KeyCoins) (kc : P.Row → P.KeyCoins) :
    keysOf (withSetup T₀ A) (some b) (relab b k kc) none =
      keysOf (withSetup T₀ A) (some b) k (some fun i => P.pubKey (A i) (kc i)) := by
  funext i a
  by_cases h : a = b i
  · subst h
    simp only [keysOf, relab, branchEquiv, Equiv.coe_fn_symm_mk, Option.getD_some, ↓reduceIte]
  · simp only [keysOf, relab, branchEquiv, Equiv.coe_fn_symm_mk, Option.getD_some, h,
      ↓reduceIte]
    rfl

/-- Hybrid 3 on the relabelled coins and the reduction's flat state agree after erasure. -/
theorem erase_core3 (T₀ : P.Table) (A : P.Row → P.RowPub) (v : P.Table) (n : FirstNonce P)
    (b : P.Row → ZMod 2) (k : P.Row × ZMod 2 → P.KeyCoins) (kc : P.Row → P.KeyCoins) (ρ : P.Seed)
    (ab : P.OutSeed) :
    eraseCore (core3 (withSetup T₀ A) v n b (relab b k kc) ρ ab) =
      eraseCore (coreOf HybCfg.h2
        ⟨withSetup T₀ A, v, n, b, k, fun i => P.pubKey (A i) (kc i), ρ, ab⟩) := by
  have hk : (fun ia : P.Row × ZMod 2 => relab b k kc (ia.1, b ia.1)) =
      fun ia => k (ia.1, b ia.1) := funext fun ia => ite_eq_left rfl
  simp only [core3, coreOf, HybCfg.h2, HybCfg.h3, eraseCore, Bool.false_eq_true, ↓reduceIte,
    keysOf_relab, hk]

/-! ### The identifications -/

section Ident

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- The relation of the identifications: the hybrid's flat state and the reduction's, given the
challenge, agree after erasure. -/
def RelR (s₁ : Core P × P.BindTable) (s₂ : RState P × Lattice.Challenge P) : Prop :=
  eraseS s₁ = eraseS (flatOf s₂.1 s₂.2)

omit [Nonempty P.RowPub] in
/-- One activation of the two machines, from related states, followed by continuations that agree
on related states (the step of `run_eq_of_rel`). -/
theorem R0_comp_step (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (q : RIdx P)
    (s₁ : Core P × P.BindTable) (r : RState P) (ch : Lattice.Challenge P) (hR : RelR s₁ (r, ch))
    {V β : Type} (g : (Empty ⊕ Empty) ⊕ RLend P q ↪ V)
    (k₁ : RSpec P q × (Core P × P.BindTable) →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (k₂ : RSpec P q × (RState P × Lattice.Challenge P) →
      ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (hk : ∀ x s₁' s₂', RelR s₁' s₂' → k₁ (x, s₁') = k₂ (x, s₂')) :
    ProbOracleComp.simulate (wireMap g) ((flatCore P scfg HybCfg.h2.knobs q).run s₁) >>= k₁ =
      ProbOracleComp.simulate (wireMap g)
        ((((R0 P keyS scfg).comp ((keyWorld P law) κ)).handle q).run (r, ch)) >>= k₂ := by
  have hk₁ : ∀ x s, k₁ (x, s) = k₁ (x, eraseS s) := fun x s =>
    (hk x s (.running s, ch) rfl).trans (hk x (eraseS s) (.running s, ch) (eraseS_idem s)).symm
  have hk₂ : ∀ x t, k₂ (x, (RState.running t, ch)) = k₁ (x, t) := fun x t =>
    (hk x t (.running t, ch) rfl).symm
  have hE : ∀ s, (fun x => (x.1, eraseS x.2)) <$> (flatCore P scfg HybCfg.h2.knobs q).run s =
      (fun x => (x.1, eraseS x.2)) <$> (flatCore P scfg HybCfg.h2.knobs q).run (eraseS s) :=
    flatCore_erase scfg false q
  have key : ∀ s, ProbOracleComp.simulate (wireMap g) ((flatCore P scfg HybCfg.h2.knobs q).run s)
      >>= k₁ = ProbOracleComp.simulate (wireMap g)
        ((fun x => (x.1, eraseS x.2)) <$> (flatCore P scfg HybCfg.h2.knobs q).run s) >>= k₁ := by
    intro s
    rw [ProbOracleComp.simulate_map, bind_map_left]
    exact bind_congr fun x => hk₁ x.1 x.2
  rw [R0_comp_handle]
  show _ = ProbOracleComp.simulate (wireMap g) ((fun x => (x.1, (RState.running x.2, ch))) <$>
    (flatCore P scfg HybCfg.h2.knobs q).run (flatOf r ch)) >>= k₂
  rw [ProbOracleComp.simulate_map, bind_map_left]
  simp only [hk₂]
  rw [key, key, hE, hR, ← hE]

omit [Nonempty P.RowPub] in
/-- **`SFlat` at the knobs of hybrids 2 and 3 runs as `R0` composed with a key world**, given a
coupling of the initial laws whose support is related by `RelR`. -/
theorem R0_comp_run_eq (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (cfg : HybCfg)
    (hinit : ∃ ν : PMF ((Core P × P.BindTable) × (RState P × Lattice.Challenge P)),
      (∀ x ∈ ν.support, RelR x.1 x.2) ∧
      (SFlat P keyS scfg HybCfg.h2.knobs cfg).init.eval = ν.map Prod.fst ∧
      ((R0 P keyS scfg).comp ((keyWorld P law) κ)).init.eval = ν.map Prod.snd)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SFlat P keyS scfg HybCfg.h2.knobs cfg).run Z ρ =
      ((R0 P keyS scfg).comp ((keyWorld P law) κ)).run Z ρ :=
  QMachine.run_eq_of_rel _ _ RelR (fun q s₁ (s₂ : RState P × Lattice.Challenge P) hR _ _ g k₁ k₂ hk
      =>
    R0_comp_step keyS scfg law κ q s₁ s₂.1 s₂.2 hR g k₁ k₂ hk) hinit Z ρ

/-! #### Uniform keys -/

/-- The coupling of the uniform-key world: the reduction's initial law and the challenge, with
hybrid 2's initial core on the challenge (the reduction's flat state) beside them. -/
noncomputable def νUniform : PMF ((Core P × P.BindTable) × (RState P × Lattice.Challenge P)) :=
  (𝒰 (P.Row → P.RowPub)).bind fun A =>
  (𝒰 (P.Row → P.Key)).bind fun K =>
  (𝒰 P.BindTable).bind fun Hb =>
  (𝒰 P.Table).bind fun T₀ =>
  (𝒰 P.Table).bind fun v =>
  (𝒰 (FirstNonce P)).bind fun n =>
  (𝒰 (P.Row → ZMod 2)).bind fun b =>
  (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k =>
  (𝒰 P.Seed).bind fun ρ =>
  (𝒰 P.OutSeed).bind fun ab =>
  PMF.pure ((coreOf HybCfg.h2 ⟨withSetup T₀ A, v, n, b, k, K, ρ, ab⟩, Hb),
    (RState.pending ⟨Hb, T₀, v, n, b, k, ρ, ab⟩, fun i => (A i, K i)))

theorem νUniform_fst :
    (SFlat P keyS scfg HybCfg.h2.knobs HybCfg.h2).init.eval = (νUniform keyS).map Prod.fst := by
  simp only [νUniform, SFlat, initCore, drawAll, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind]
  simp only [PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 P.BindTable),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 P.Table),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 (FirstNonce P)),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 (P.Row → ZMod 2)),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (samplePi (ι := P.Row × ZMod 2) keyS).eval]
  simp only [PMF.bind_comm (𝒰 (P.Row → P.RowPub)) (𝒰 P.BindTable)]
  refine congrArg _ (funext fun Hb => ?_)
  rw [uniform_withSetup (fun T₀ => (𝒰 P.Table).bind fun v =>
    (𝒰 (FirstNonce P)).bind fun n =>
    (𝒰 (P.Row → ZMod 2)).bind fun b =>
    (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k =>
    (𝒰 (P.Row → P.Key)).bind fun K =>
    (𝒰 P.Seed).bind fun ρ =>
    (𝒰 P.OutSeed).bind fun ab =>
    PMF.pure (coreOf HybCfg.h2 ⟨T₀, v, n, b, k, K, ρ, ab⟩, Hb))]

theorem νUniform_snd (κ : ℕ) :
    ((R0 P keyS scfg).comp ((keyWorld P (keyUniform P)) κ)).init.eval =
      (νUniform keyS).map Prod.snd := by
  simp only [νUniform, QMachine.comp, R0, initR, keyWorld, keyUniform, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind]

theorem νUniform_rel : ∀ x ∈ (νUniform (P := P) keyS).support, RelR x.1 x.2 := by
  intro x hx
  simp only [νUniform, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨A, -, K, -, Hb, -, T₀, -, v, -, n, -, b, -, k, -, ρ, -, ab, -, rfl⟩ := hx
  rfl

/-! #### Real keys -/

/-- The coupling of the real-key world: the challenge's coins `kc` drawn with the reduction's coins;
hybrid 3's core on the relabelled coins `relab b k kc`, and the reduction's state. -/
noncomputable def νReal : PMF ((Core P × P.BindTable) × (RState P × Lattice.Challenge P)) :=
  (𝒰 (P.Row → P.RowPub)).bind fun A =>
  (samplePi (ι := P.Row) keyS).eval.bind fun kc =>
  (𝒰 P.BindTable).bind fun Hb =>
  (𝒰 P.Table).bind fun T₀ =>
  (𝒰 P.Table).bind fun v =>
  (𝒰 (FirstNonce P)).bind fun n =>
  (𝒰 (P.Row → ZMod 2)).bind fun b =>
  (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k =>
  (𝒰 P.Seed).bind fun ρ =>
  (𝒰 P.OutSeed).bind fun ab =>
  PMF.pure ((core3 (withSetup T₀ A) v n b (relab b k kc) ρ ab, Hb),
    (RState.pending ⟨Hb, T₀, v, n, b, k, ρ, ab⟩, fun i => (A i, P.pubKey (A i) (kc i))))

theorem νReal_fst :
    (SFlat P keyS scfg HybCfg.h2.knobs HybCfg.h3).init.eval = (νReal keyS).map Prod.fst := by
  simp only [νReal, SFlat, initCore, drawAll, coreOf_h3, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, PMF.bind_const]
  simp only [PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 P.BindTable),
    PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 P.Table),
    PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 (FirstNonce P)),
    PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 (P.Row → ZMod 2))]
  simp only [PMF.bind_comm (𝒰 (P.Row → P.RowPub))
    (𝒰 P.BindTable)]
  refine congrArg _ (funext fun Hb => ?_)
  rw [uniform_withSetup (fun T₀ => (𝒰 P.Table).bind fun v =>
    (𝒰 (FirstNonce P)).bind fun n =>
    (𝒰 (P.Row → ZMod 2)).bind fun b =>
    (samplePi (ι := P.Row) keyS).eval.bind fun kc =>
    (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k =>
    (𝒰 P.Seed).bind fun ρ =>
    (𝒰 P.OutSeed).bind fun ab =>
    PMF.pure (core3 T₀ v n b (relab b k kc) ρ ab, Hb))]
  refine congrArg _ (funext fun T₀ => congrArg _ (funext fun v => congrArg _ (funext fun n =>
    congrArg _ (funext fun b => ?_))))
  exact (samplePi_relabel keyS b (fun k => (𝒰 P.Seed).bind fun ρ =>
    (𝒰 P.OutSeed).bind fun ab =>
    PMF.pure (core3 T₀ v n b k ρ ab, Hb))).symm

theorem νReal_snd (κ : ℕ) :
    ((R0 P keyS scfg).comp ((keyWorld P (keyReal P keyS)) κ)).init.eval =
      (νReal keyS).map Prod.snd := by
  simp only [νReal, QMachine.comp, R0, initR, keyWorld, keyReal, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map,
    PMF.bind_bind, PMF.pure_bind]

theorem νReal_rel : ∀ x ∈ (νReal (P := P) keyS).support, RelR x.1 x.2 := by
  intro x hx
  simp only [νReal, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨A, -, kc, -, Hb, -, T₀, -, v, -, n, -, b, -, k, -, ρ, -, ab, -, rfl⟩ := hx
  exact congrArg (fun c => (c, Hb)) (erase_core3 T₀ A v n b k kc ρ ab)

/-! #### The two worlds of the key game -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
  (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)

/-- **Uniform keys: `R0` against the right world runs as hybrid 2.** -/
theorem R0_comp_right_run (κ : ℕ) :
    ((R0 P keyS scfg).comp ((KeyGame P keyS).right κ)).run Z ρ =
      ((SOuter P keyS scfg HybCfg.h2).comp (hashTable P)).run Z ρ := by
  rw [SOuter_comp_hashTable_run]
  exact (R0_comp_run_eq keyS scfg (keyUniform P) κ HybCfg.h2
    ⟨νUniform keyS, νUniform_rel keyS, νUniform_fst keyS scfg,
      νUniform_snd keyS scfg κ⟩ Z ρ).symm

/-- **Real keys: `R0` against the left world runs as hybrid 3.** -/
theorem R0_comp_left_run (κ : ℕ) :
    ((R0 P keyS scfg).comp ((KeyGame P keyS).left κ)).run Z ρ =
      ((SOuter P keyS scfg HybCfg.h3).comp (hashTable P)).run Z ρ := by
  rw [SOuter_comp_hashTable_run]
  exact (R0_comp_run_eq keyS scfg (keyReal P keyS) κ HybCfg.h3
    ⟨νReal keyS, νReal_rel keyS, νReal_fst keyS scfg, νReal_snd keyS scfg κ⟩ Z ρ).symm

/-! ### Step 3 -/

/-- **Step 3**: in the composite of `SenderCase`, the gap between hybrids 2 and 3 is the advantage
term of `SenderCase` with the reduction `R0` (left world real keys, hybrid 3; right world uniform
keys, hybrid 2). -/
theorem step3S {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h2).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h3).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal| =
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((R0 P keyS scfg).comp ((KeyGame P keyS).left κ))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((R0 P keyS scfg).comp ((KeyGame P keyS).right κ))).run Z ρ).toOuterMeasure S).toReal| :=
              by
  have hl : (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((R0 P keyS scfg).comp ((KeyGame P keyS).left κ))).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h3).comp (hashTable P))).run Z ρ :=
    QMachine.run_comp_congr _ (fun Y σ => R0_comp_left_run keyS scfg Y σ κ) Z ρ
  have hr : (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((R0 P keyS scfg).comp ((KeyGame P keyS).right κ))).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h2).comp (hashTable P))).run Z ρ :=
    QMachine.run_comp_congr _ (fun Y σ => R0_comp_right_run keyS scfg Y σ κ) Z ρ
  rw [hl, hr]
  exact abs_sub_comm _ _

end Ident

end EchoOT.BatchOTq.Sender.Key
