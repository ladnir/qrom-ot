import EchoOT.BatchOTq.Sender.Back.Step7
import EchoOT.BatchOTq.Sender.Back.Agree
import EchoOT.BatchOTq.Sender.Back.Flags
import EchoOT.BatchOTq.Sender.Inv.Flags
import EchoOT.BatchOTq.Sender.Inv.Cost
import CslibFrontier.Crypto.Protocols.UC.Quantum.CompKernel
import CslibFrontier.Crypto.Protocols.UC.Quantum.CompUntilBad
import EchoOT.BatchOTq.Sender.Bridge.E1
import EchoOT.BatchOTq.Sender.Bridge.Erase

/-!
# The corrupt-sender steps on the environment composite

Every step of the corrupt-sender chain, stated on the environment composite of `SenderCase`,
`((A κ {0}).liftRight …).comp N` run on `Z ρ`, for the closed machines `N` of the chain.

* **Steps 6a, 6 and 7 for every closed packet hash `H`.** The handler-level lemmas of
  `Sender/Back/` (`vLazy_step`, `bLazy_step`/`bLazy_keep`, `step7_kernel`/`step7_keep`,
  `step6_agree`) are lifted through `.comp H` by `QMachine.run_comp_eq_of_kernel` and
  `QMachine.advantage_run_comp_le_of_identicalUntilBad`; step 6's bad event is bounded by
  `Inv.step6_bad_le` with `flag1_prob`/`flag2_prob`. The chain uses them at
  `H = hashOf (extractableHash P)` (the "full" composite).
* **The cost glue for E1** (`link_cost_hash`): with `M = X.comp (SFix kn cfg)` directly above the
  hash, `bindCost ≤ Qb` on `(X.host WZ).link Z` gives `hashCost ≤ Qb + 1` on
  `(M.host WZ).link Z` (`QMachine.host_comp_link`, `Machine.link_comp`, `Inv.SFix_link_cost_bind`).
* **Steps 4 and 9** (E1, `ε₁ (Qb + 1)`) and the exact step 9→10 (`vLazy`, over `hashTable P`).

## Main definitions

* `full`, `blind`: the composites of `SOuter cfg` with the extractable oracle, passing `ê`
  (`hashOf`) or replying `none` (`hashOfBlind ∘ forget`).

## Main results

* `vLazy_comp_run_of`, `bLazy_comp_run_of`, `step6a_comp_run`, `step7_comp_run_of`,
  `step6_comp_le`: the machine-level lifts, every closed `H`.
* `step6aS_exec`, `step6S_exec`, `step7S_exec`: steps 6a, 6, 7 on the full composite.
* `link_cost_hash`: the cost glue.
* `step4S_exec`, `step9S_exec`, `step9to10S_exec`.
-/

namespace EchoOT.BatchOTq.Sender.Case

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction
  EchoOT.BatchOTq.Sender.Back EchoOT.BatchOTq.Sender.Bridge

open scoped NNReal ENNReal

variable {P : Params}

/-! ### The full and the blind composite -/

section Composites

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P) in
/-- **The full composite** of hybrid `cfg`: `SOuter cfg` over the extractable oracle, whose
`extract` replies the measured `ê`. -/
noncomputable abbrev full (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (cfg : HybCfg) :=
  (SOuter P keyS scfg cfg).comp (hashOf (extractableHash P))

variable (P) in
/-- **The blind composite** of hybrid `cfg`: `SOuter cfg` over `forget` of the extractable
oracle, whose `extract` replies `none`. -/
noncomputable abbrev blind (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (cfg : HybCfg) :=
  (SOuter P keyS scfg cfg).comp (hashOfBlind (forget (extractableHash P)))

end Composites

/-! ### Steps 6a, 6 and 7 below every closed packet hash -/

section Lifts

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)
  {OH : Type} [Wires OH]
  (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Lazy `v` below every closed `H`**: `run_comp_eq_of_kernel` with `vLazy_step` and
`vLazy_init`, for every configuration and every knob. -/
theorem vLazy_comp_run_of (kn : Knobs) (cfg : HybCfg)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg kn { cfg with vLazy := false }).comp H).run Y ρ =
      ((SFix P keyS scfg kn { cfg with vLazy := true }).comp H).run Y ρ :=
  QMachine.run_comp_eq_of_kernel (SFix P keyS scfg kn { cfg with vLazy := false })
    (SFix P keyS scfg kn { cfg with vLazy := true }) (fun _ => True) μV
    (fun q s _ τ oracle t => vLazy_step scfg kn q s τ oracle t)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (vLazy_init keyS cfg) (fun _ _ => trivial) H Y ρ

/-- **Lazy `(b, ab)` below every closed `H`**: `run_comp_eq_of_kernel` with `bLazy_step`,
`bLazy_keep` and `bLazy_init`, for every configuration with honest opposite keys. -/
theorem bLazy_comp_run_of (kn : Knobs) (cfg : HybCfg) (hopp : cfg.opp = .honest)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg kn { cfg with bLazy := false }).comp H).run Y ρ =
      ((SFix P keyS scfg kn { cfg with bLazy := true }).comp H).run Y ρ :=
  QMachine.run_comp_eq_of_kernel (SFix P keyS scfg kn { cfg with bLazy := false })
    (SFix P keyS scfg kn { cfg with bLazy := true }) InvB μB
    (fun q s hs τ oracle t => bLazy_step scfg kn q s hs τ oracle t)
    (fun q s hs τ oracle t r s' t' h => bLazy_keep scfg kn q s hs τ oracle t r s' t' h)
    (bLazy_init keyS cfg hopp) (initCore_invB keyS { cfg with bLazy := true } hopp) H Y ρ

/-- **Step 6a below every closed `H`**: hybrid 5 and hybrid 5 with lazy `v`, `b`, `ab`. -/
theorem step6a_comp_run (kn : Knobs) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg kn HybCfg.h5).comp H).run Y ρ =
      ((SFix P keyS scfg kn HybCfg.h5L).comp H).run Y ρ :=
  (vLazy_comp_run_of keyS scfg H kn HybCfg.h5 Y ρ).trans
    (bLazy_comp_run_of keyS scfg H kn { HybCfg.h5 with vLazy := true } rfl Y ρ)

/-- **Step 7 below every closed `H`**: the `sim` back end of hybrid 7 runs as the `mixed` back end
of hybrid 6 (`run_comp_eq_of_kernel` with `step7_kernel`, `step7_keep`, `step7_init`). -/
theorem step7_comp_run_of (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg ⟨.sim, true⟩ HybCfg.h7).comp H).run Y ρ =
      ((SFix P keyS scfg ⟨.mixed, true⟩ HybCfg.h6).comp H).run Y ρ :=
  QMachine.run_comp_eq_of_kernel (SFix P keyS scfg ⟨.sim, true⟩ HybCfg.h7)
    (SFix P keyS scfg ⟨.mixed, true⟩ HybCfg.h6) Inv7 (μ7 scfg)
    (fun q s hs τ oracle t => step7_kernel scfg hrows hsolve q s hs τ oracle t)
    (fun q s hs τ oracle t r s' t' h => step7_keep scfg q s hs τ oracle t r s' t' h)
    (step7_init keyS scfg) (fun s hs => (initCore_inv7 keyS s hs).1) H Y ρ

omit [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- The flag bound at flight 3 in the form of `Inv.step6_bad_le`. -/
theorem hδ₁_of {pz ps : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps) (T : P.Table) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (e : Option P.Packet) :
    (drawSlice (P := P) .lazy).eval.toOuterMeasure
        {v | ZeroAt (refreshT ρ T v) ρ k e ∨ SepAt (refreshT ρ T v) ρ k e} ≤
      (((pz + ps).toNNReal : ℝ≥0) : ℝ≥0∞) :=
  flag1_prob hz hs T ρ k e

omit [Nonempty P.Table] [Nonempty P.Seed] in
/-- The flag bound at the decision in the form of `Inv.step6_bad_le`. -/
theorem hδ₂_of {pr : ℝ} (hpr : 0 ≤ pr) (hr : RankBound P pr) (T : P.Table) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) :
    (Inv.drawBAb P).eval.toOuterMeasure {y | RankAt T ρ k y.1 y.2 (some f4)} ≤
      ((pr.toNNReal : ℝ≥0) : ℝ≥0∞) :=
  flag2_prob hpr hr T ρ k f4

/-- **Step 6 below every closed `H`**: the honest back end of hybrid 5L and the mixed back end of
hybrid 6 give every event probabilities within `pz + ps + pr` (identical until
`flag₁ ∨ flag₂`, `step6_agree`; the flags by `Inv.step6_bad_le`). -/
theorem step6_comp_le {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps) (hpr : 0 ≤ pr)
    (hr : RankBound P pr) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((((SFix P keyS scfg ⟨.honest, true⟩ HybCfg.h5L).comp H).run Y ρ).toOuterMeasure S).toReal -
      ((((SFix P keyS scfg ⟨.mixed, true⟩ HybCfg.h6).comp H).run Y ρ).toOuterMeasure S).toReal| ≤
      pz + ps + pr := by
  rw [toReal_toOuterMeasure_eq, toReal_toOuterMeasure_eq, ← run_map_eq, ← run_map_eq,
    ← Game.coe_advantage]
  have h1 := QMachine.advantage_run_comp_le_of_identicalUntilBad (σ := Core P)
    (init₁ := initCore P keyS HybCfg.h5L) (init₂ := initCore P keyS HybCfg.h6)
    (h₁ := coreHandle scfg ⟨.honest, true⟩) (h₂ := coreHandle scfg ⟨.mixed, true⟩)
    (bad := fun c : Core P => c.flag₁ = true ∨ c.flag₂ = true) (step6_agree scfg) rfl H
    (eventBool S <$> Y) ρ
  have h2 := Inv.step6_bad_le keyS scfg ⟨.honest, true⟩ HybCfg.h5L rfl rfl rfl
    (pz + ps).toNNReal pr.toNNReal (hδ₁_of hz hs) (hδ₂_of hpr hr) H (eventBool S <$> Y) ρ
  have h3 := h1.trans h2
  have h0 : (0 : ℝ) ≤ pz + ps := add_nonneg (zeroBound_nonneg hz) (sepBound_nonneg hs)
  calc (Game.advantage (((SFix P keyS scfg ⟨.honest, true⟩ HybCfg.h5L).comp H).run
          (eventBool S <$> Y) ρ)
        (((SFix P keyS scfg ⟨.mixed, true⟩ HybCfg.h6).comp H).run (eventBool S <$> Y) ρ) : ℝ)
      ≤ (((pz + ps).toNNReal + pr.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h3
    _ = pz + ps + pr := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ hpr]

end Lifts

/-! ### Steps 6a, 6 and 7 on the environment composite -/

section Env

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)
  {OH : Type} [Wires OH]
  (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 6a, `SOuter` form**, below every closed `H`. -/
theorem step6a_outer_run {W β : Type} [Wires W] (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P))
    β)
    (σ : DeviceState (Wires.card W) Ref Unit) :
    ((SOuter P keyS scfg HybCfg.h5).comp H).run Y σ =
      ((SOuter P keyS scfg HybCfg.h5L).comp H).run Y σ := by
  rw [SOuter_comp_run keyS scfg H, SOuter_comp_run keyS scfg H]
  exact step6a_comp_run keyS scfg H _ Y σ

/-- **Step 7, `SOuter` form**, below every closed `H`. -/
theorem step7_outer_run (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct) {W β : Type}
    [Wires W] (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) β)
    (σ : DeviceState (Wires.card W) Ref Unit) :
    ((SOuter P keyS scfg HybCfg.h6).comp H).run Y σ =
      ((SOuter P keyS scfg HybCfg.h7).comp H).run Y σ := by
  rw [SOuter_comp_run keyS scfg H, SOuter_comp_run keyS scfg H]
  exact (step7_comp_run_of keyS scfg H hrows hsolve Y σ).symm

/-- **Step 6a on the environment composite** (`full h5 = full h5L`), below every closed `H`. -/
theorem step6aS_exec
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h5).comp H)).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h5L).comp H)).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => step6a_outer_run keyS scfg H Y σ) Z ρ

/-- **Step 7 on the environment composite** (`full h6 = full h7`), below every closed `H`. -/
theorem step7S_exec (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h6).comp H)).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h7).comp H)).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => step7_outer_run keyS scfg H hrows hsolve Y σ) Z ρ

/-- **Step 6 on the environment composite** (`|full h5L − full h6| ≤ pz + ps + pr`), below every
closed `H`. -/
theorem step6S_exec {pz ps pr : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps) (hpr : 0 ≤ pr)
    (hr : RankBound P pr)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h5L).comp H)).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h6).comp H)).run Z ρ).toOuterMeasure S).toReal| ≤
      pz + ps + pr := by
  rw [QMachine.run_comp _ ((SOuter P keyS scfg HybCfg.h5L).comp H),
    QMachine.run_comp _ ((SOuter P keyS scfg HybCfg.h6).comp H),
    SOuter_comp_run keyS scfg H, SOuter_comp_run keyS scfg H]
  exact step6_comp_le keyS scfg H hz hs hpr hr _ _ S

end Env

/-! ### The cost glue for E1 -/

section Cost

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- **Renaming wires keeps a port budget.** -/
theorem isCostBounded_simulate_wireMap {ι V V' β : Type} {L Q : ι → Type} (f : V ↪ V')
    {cost : ι → ℕ} {program : ProbOracleComp (QPorts V L Q) β} {n : ℕ}
    (h : OracleComp.IsCostBounded (portCost (LE := L) (WZ := V) cost) program n) :
    OracleComp.IsCostBounded (portCost (LE := L) (WZ := V') cost)
      (ProbOracleComp.simulate (wireMap f) program) n := by
  have := ((OracleComp.IsCostBoundedPot.of_isCostBounded (Φ := fun _ : β => 0) (m := 0) h
    fun _ => le_rfl).simulate_wireMap f).toIsCostBounded
  rwa [Nat.zero_add] at this

/-- **The cost glue for E1**: for a machine `X` above `SFix kn cfg` (the adversary layer of
`SenderCase`), a program `Z` whose link with `X` makes packet-hash queries of cost at most `Qb`
(`bindCost`) is linked against `X.comp (SFix kn cfg)` into a program whose calls of the packet hash
cost at most `Qb + 1` under `hashCost` (queries and reads; the one read is the receiver's
verification read). -/
theorem link_cost_hash {OA ιE : Type} {LE E : ιE → Type}
    (X : QMachine OA (RLend P) (RSpec P) LE E) (kn : Knobs) (cfg : HybCfg) {WZ α : Type}
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Qb : ℕ}
    (hQb : OracleComp.IsCostBounded (portCost (bindCost P)) ((X.host WZ).link Z) Qb) :
    OracleComp.IsCostBounded (portCost hashCost)
      (((X.comp (SFix P keyS scfg kn cfg)).host WZ).link Z) (Qb + 1) := by
  rw [QMachine.host_comp_link, Machine.link_comp]
  exact isCostBounded_simulate_wireMap _
    (Inv.SFix_link_cost_bind scfg kn keyS cfg hashCost (by simp [hashCost]) (fun _ => rfl)
      (fun _ => by simp [hashCost]) (WZ ⊕ OA) hQb)

end Cost

/-! ### Steps 4 and 9 (E1) and the step 9→10 -/

section E1

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
  {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The environment composite of `SOuter cfg` over a closed `H` is the composite of
`X.comp (SFix cfg.knobs cfg)` with `H`. -/
theorem env_run_eq_fix {OH : Type} [Wires OH]
    (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty (HashLend P) (HashSpec P))
    (cfg : HybCfg)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg cfg).comp H)).run Z ρ =
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (SFix P keyS scfg cfg.knobs cfg)).comp H).run Z ρ :=
  (QMachine.run_comp_congr _ (fun Y σ => SOuter_comp_run keyS scfg H cfg Y σ) Z ρ).trans
    (QMachine.run_comp_assoc _ (SFix P keyS scfg cfg.knobs cfg) H Z ρ).symm

/-- **Step 4** (E1): hybrid 3 over `hashTable P` and the blind composite of hybrid 3 give every
event probabilities within `ε₁ (Qb + 1)`, under `bindCost ≤ Qb`. -/
theorem step4S_exec
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {Qb : ℕ}
    (hQb : OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h3).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (blind P keyS scfg HybCfg.h3)).run Z ρ).toOuterMeasure S).toReal| ≤
      extractErr₁ P.wb (Qb + 1) := by
  rw [env_run_eq_fix keyS scfg A κ (hashTable P), env_run_eq_fix keyS scfg A κ]
  exact abs_run_comp_hashTable_extractable_le _ Z ρ S
    (link_cost_hash keyS scfg _ HybCfg.h3.knobs HybCfg.h3 Z hQb)

/-- **Step 9** (E1): the blind composite of hybrid 8 and hybrid 8 over `hashTable P` give every
event probabilities within `ε₁ (Qb + 1)`, under `bindCost ≤ Qb`. -/
theorem step9S_exec
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {Qb : ℕ}
    (hQb : OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (blind P keyS scfg HybCfg.h8)).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((SOuter P keyS scfg HybCfg.h8).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal| ≤
      extractErr₁ P.wb (Qb + 1) := by
  rw [env_run_eq_fix keyS scfg A κ (hashTable P), env_run_eq_fix keyS scfg A κ]
  exact abs_run_comp_extractable_hashTable_le _ Z ρ S
    (link_cost_hash keyS scfg _ HybCfg.h8.knobs HybCfg.h8 Z hQb)

/-- **The step 9→10** (exact, `vLazy`): hybrid 8 and hybrid 9 with eager `v` over `hashTable P`. -/
theorem step9to10S_exec
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h8).comp (hashTable P))).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h9E).comp (hashTable P))).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => by
    rw [SOuter_comp_run keyS scfg (hashTable P), SOuter_comp_run keyS scfg (hashTable P)]
    exact (vLazy_comp_run keyS scfg HybCfg.h8.knobs HybCfg.h8 Y σ).symm) Z ρ

end E1

end EchoOT.BatchOTq.Sender.Case
