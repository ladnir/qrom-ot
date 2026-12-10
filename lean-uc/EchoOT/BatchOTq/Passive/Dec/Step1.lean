module

public import EchoOT.BatchOTq.Passive.Pilot
public import EchoOT.BatchOTq.Receiver.Rows.Hiding
public import EchoOT.BatchOT.Model.Sound
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Step 1 of the passive chain: the decoding failure

P0 proved `step1_le_of`: the hybrids `h0` (decrypted labels, the receiver's checks) and `h1` (the
true labels `rᵢ + bᵢ Δ`, accept) are within the probability of `DecBad` on the draws `drawAll`.
This file bounds that probability by `S.decFail` (`Params.Sound.dec_correct`), as the old
`badOf_avg_le` (`lean/EchoOT/BatchOT/Passive/Proofs/Lattice.lean`) did, on the `PMF`
`(drawAll …).eval`:

* `decBad_iff`: on the programmed table of `h0` the sender opens the prescribed keys
  (`key_programFirst`: the honest key on `bᵢ`, `K i (bᵢ + 1)` on the other branch), and the
  programming does not touch the row and shared setup; the tweak `bᵢ Γ` cancels. So `DecBad` is
  `dec_correct`'s integrand `DecFails` with `μ i a = rᵢ + a Δ₀` and `other i = K i (bᵢ + 1)`, on the
  coins `proj d`.
* `drawAll_map_proj`: the law of those coins is the parameters `(b, K, r, Δ₀)` followed by the
  coins that `dec_correct` averages, in its order (`innerLaw`): the draws the event does not read
  average out, the others commute, and the row and shared setup of a uniform table are uniform and
  independent (`uniform_table_setups`).
* `innerLaw_le`: `dec_correct` on `innerLaw`, through the real averages (`average_bind`,
  `average_samplePi` with `keyS.eval = P.keyLaw`, `encS.eval = P.encLaw`).
* `decBad_le`: the bound, for every value of the parameters (`toReal_bind_le`).

## Main results

* `decBad_le`: `Pr[DecBad] ≤ S.decFail`.
* `step1P`: `|Pr_h0 − Pr_h1| ≤ S.decFail` for every program `Y` and every `ρ`.
* `step1P_env`: the same in the environment form of `PassiveCase`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Dec

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params}

/-! ### Real averages of finite laws -/

section Average

variable {X : Type} [Fintype X]

/-- The probability of an event under a finite law is the average of its indicator. -/
theorem toReal_toOuterMeasure_eq_average (p : PMF X) (s : Set X) [DecidablePred (· ∈ s)] :
    (p.toOuterMeasure s).toReal = average p fun x => if x ∈ s then 1 else 0 := by
  have hne : ∀ x ∈ (Finset.univ : Finset X), s.indicator p x ≠ ⊤ := fun x _ => by
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, p.apply_ne_top]
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- The average under a point mass is the value at the point. -/
theorem average_pure (x : X) (f : X → ℝ) : average (PMF.pure x) f = f x := by
  classical
  unfold average
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [PMF.pure_apply, hy]) (by simp)]
  simp [PMF.pure_apply]

/-- The average over independent draws of `S` is `averagePi S.eval`. -/
theorem average_samplePi {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (S : ProbComp α)
    (f : (ι → α) → ℝ) : average (samplePi S).eval f = averagePi S.eval f := by
  unfold average averagePi
  simp only [Receiver.Rows.samplePi_eval, ENNReal.toReal_prod]

end Average

/-- If every continuation gives an event probability at most `ε`, so does the bound law. -/
theorem toReal_bind_le {α β : Type} (p : PMF α) (f : α → PMF β) (s : Set β) {ε : ℝ}
    (h : ∀ a, ((f a).toOuterMeasure s).toReal ≤ ε) : ((p.bind f).toOuterMeasure s).toReal ≤ ε := by
  obtain ⟨a₀, -⟩ := p.support_nonempty
  have hε : 0 ≤ ε := le_trans ENNReal.toReal_nonneg (h a₀)
  have h' : ∀ a, (f a).toOuterMeasure s ≤ ENNReal.ofReal ε := fun a =>
    (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hε).2 (h a)
  refine ENNReal.toReal_le_of_le_ofReal hε ?_
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, p a * (f a).toOuterMeasure s ≤ ∑' a, p a * ENNReal.ofReal ε :=
        tsum_le_tsum fun a => by gcongr; exact h' a
    _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-! ### The decoding event in the form of `dec_correct` -/

/-- **The integrand of `Params.Sound.dec_correct`**: some row decrypts its branch `bᵢ` to
something other than `μ i bᵢ`. -/
def DecFails (b : P.Row → ZMod 2) (μ : P.Row → ZMod 2 → P.L) (other : P.Row → P.Key)
    (A : P.Row → P.RowPub) (DU : P.SharedPub) (D₀ D₁ : P.Offset) (kc : P.Row → P.KeyCoins)
    (ec : P.Row → P.EncCoins) : Prop :=
  ∃ i, P.dec DU (P.secret (kc i))
      (P.encrypt (A i) DU (fun a => if a = b i then P.pubKey (A i) (kc i) else other i)
        (μ i) (P.offset D₀ D₁) (ec i)) (b i) (P.offset D₀ D₁ (b i)) ≠ μ i (b i)

variable (P) in
/-- The parameters of `dec_correct` drawn by `drawAll`: the raw choice, the uniform keys, the raw
labels and `Δ₀`. -/
abbrev Outer : Type := (P.Row → ZMod 2) × (P.Row → ZMod 2 → P.Key) × (P.Row → P.L) ×
  {Δ : P.L // P.π Δ = 1}

variable (P) in
/-- The coins averaged in `dec_correct`: row setup, shared setup, offsets, key and encryption
coins. -/
abbrev Inner : Type := (P.Row → P.RowPub) × P.SharedPub × P.Offset × P.Offset ×
  (P.Row → P.KeyCoins) × (P.Row → P.EncCoins)

/-- The coins of the draws that the decoding event reads. -/
def proj {H : RowHiding P} (d : Draws P H) : Outer P × Inner P :=
  ((d.b, d.K, d.sc.r, d.sc.Δ₀), (d.T₀.setup, d.T₀.shared, d.sc.D₀, d.sc.D₁, d.kc, d.sc.enc))

/-- The decoding event on the coins it reads: the honest plaintexts `rᵢ + a Δ₀`, the opposite
keys `K i (bᵢ + 1)`. -/
def BadSet : Set (Outer P × Inner P) :=
  {x | DecFails x.1.1 (fun i a => x.1.2.2.1 i + a • x.1.2.2.2.1) (fun i => x.1.2.1 i (x.1.1 i + 1))
    x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2}

/-- **The decoding event of step 1 is `dec_correct`'s integrand** on the coins it reads: the
programming does not touch the row and shared setup, and opens the prescribed keys
(`key_programFirst`), the honest key on `bᵢ` and `K i (bᵢ + 1)` on the other branch; the receiver's
label is the true one exactly when its decryption is the honest plaintext (the tweak `bᵢ Γ`
cancels). -/
theorem decBad_iff (hpad : ∀ x : P.Pad, x + x = 0) {H : RowHiding P} (d : Draws P H) :
    DecBad H d ↔ proj d ∈ BadSet := by
  have hT : d.table (PCfg.h0 P) =
      programFirst d.T₀ (firstFlight d.n) (firstPads d.n) (d.keys d.T₀ .sel) := rfl
  have hkey : ∀ i, Sender.key (d.table (PCfg.h0 P)) (firstFlight d.n) i =
      fun a => if a = d.b i then P.pubKey (d.T₀.setup i) (d.kc i) else d.K i (d.b i + 1) := by
    intro i
    funext a
    rw [hT, key_programFirst _ _ _ _ hpad]
    simp only [Draws.keys]
    split_ifs with h
    · rfl
    · rw [(zmod2_eq_or _ _).resolve_left h]
  unfold DecBad
  rw [Ne, funext_iff, not_forall]
  refine exists_congr fun i => not_congr ?_
  change P.dec (d.T₀.shared) (P.secret (d.kc i))
      (P.encrypt (d.T₀.setup i) d.T₀.shared (Sender.key (d.table (PCfg.h0 P)) (firstFlight d.n) i)
        (fun a => d.sc.r i + a • d.sc.Δ₀.1) (P.offset d.sc.D₀ d.sc.D₁) (d.sc.enc i))
      (d.b i) (P.offset d.sc.D₀ d.sc.D₁ (d.b i)) + d.b i • (d.table (PCfg.h0 P)).gamma d.ρ =
    d.sc.r i + d.b i • (d.sc.Δ₀.1 + (d.table (PCfg.h0 P)).gamma d.ρ) ↔ _
  rw [hkey i, smul_add, ← add_assoc, add_left_inj]
  rfl

/-! ### The law of the coins the event reads -/

/-- Replace the row setup and the shared setup of `T`. -/
def withSetups (T : P.Table) (A : P.Row → P.RowPub) (DU : P.SharedPub) : P.Table
  | ⟨.setupRow, i⟩ => A i
  | ⟨.setupShared, _⟩ => DU
  | a => T a

/-- Writing back the old setups undoes `withSetups`. -/
theorem withSetups_withSetups (T : P.Table) (A : P.Row → P.RowPub) (DU : P.SharedPub) :
    withSetups (withSetups T A DU) T.setup T.shared = T := by
  funext ⟨d, x⟩
  cases d <;> rfl

/-- `(T, (A, DU)) ↦ ((setups of T), T with setups (A, DU))`. -/
def setupsSwap : P.Table × ((P.Row → P.RowPub) × P.SharedPub) ≃
    ((P.Row → P.RowPub) × P.SharedPub) × P.Table where
  toFun p := ((p.1.setup, p.1.shared), withSetups p.1 p.2.1 p.2.2)
  invFun q := (withSetups q.2 q.1.1 q.1.2, (q.2.setup, q.2.shared))
  left_inv p := Prod.ext (withSetups_withSetups p.1 p.2.1 p.2.2) rfl
  right_inv q := Prod.ext rfl (withSetups_withSetups q.2 q.1.1 q.1.2)

/-- `Nonempty` instances of the setups, from a table. -/
theorem rowPub_nonempty [Nonempty P.Table] : Nonempty (P.Row → P.RowPub) :=
  ⟨(Classical.arbitrary P.Table).setup⟩

theorem sharedPub_nonempty [Nonempty P.Table] : Nonempty P.SharedPub :=
  ⟨(Classical.arbitrary P.Table).shared⟩

attribute [local instance] rowPub_nonempty sharedPub_nonempty

/-- **The setups of a uniform table are uniform and independent.** -/
theorem uniform_table_setups [Nonempty P.Table] {β : Type}
    (F : (P.Row → P.RowPub) → P.SharedPub → PMF β) :
    (𝒰 P.Table).bind (fun T => F T.setup T.shared) =
      (𝒰 (P.Row → P.RowPub)).bind fun A => (𝒰 P.SharedPub).bind fun DU => F A DU := by
  rw [← uniform_prod_bind (fun p => F p.1 p.2),
    ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv setupsSwap (fun p => F p.1 p.2)]
  simp only [setupsSwap, Equiv.coe_fn_mk, PMF.bind_const]

/-- **The coins averaged in `dec_correct`**, in its order: row setup, shared setup, the two
offsets, then the key and the encryption coins of every row. -/
noncomputable def innerLaw [Nonempty P.Table] [Nonempty P.Offset] (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) : PMF (Inner P) :=
  (𝒰 (P.Row → P.RowPub)).bind fun A => (𝒰 P.SharedPub).bind fun DU =>
    (𝒰 P.Offset).bind fun D₀ => (𝒰 P.Offset).bind fun D₁ =>
      (samplePi keyS).eval.bind fun kc => (samplePi encS).eval.bind fun ec =>
        PMF.pure (A, DU, D₀, D₁, kc, ec)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The law of the coins the event reads**: the parameters `(b, K, r, Δ₀)` of `dec_correct`
first, then the coins it averages, in its order. The other draws average out. -/
theorem drawAll_map_proj : (drawAll P encS keyS H).eval.map proj =
    (𝒰 (P.Row → ZMod 2)).bind fun b => (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K =>
      (𝒰 (P.Row → P.L)).bind fun r => (𝒰 {Δ : P.L // P.π Δ = 1}).bind fun Δ₀ =>
        (innerLaw encS keyS).map fun y => ((b, K, r, Δ₀), y) := by
  simp only [drawAll, sendCoinsS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, proj, PMF.bind_const]
  simp only [PMF.bind_comm (𝒰 P.Table) (𝒰 (P.Row → ZMod 2)),
    PMF.bind_comm (samplePi keyS).eval (𝒰 (P.Row → ZMod 2 → P.Key)),
    PMF.bind_comm (samplePi keyS).eval (𝒰 (P.Row → P.L)),
    PMF.bind_comm (samplePi keyS).eval (𝒰 {Δ : P.L // P.π Δ = 1}),
    PMF.bind_comm (samplePi keyS).eval (𝒰 P.Offset),
    PMF.bind_comm (𝒰 P.Table) (𝒰 (P.Row → ZMod 2 → P.Key)),
    PMF.bind_comm (𝒰 P.Table) (𝒰 (P.Row → P.L)),
    PMF.bind_comm (𝒰 P.Table) (𝒰 {Δ : P.L // P.π Δ = 1})]
  refine congrArg _ (funext fun b => congrArg _ (funext fun K => congrArg _ (funext fun r =>
    congrArg _ (funext fun Δ₀ => ?_))))
  simp only [innerLaw, PMF.map_bind, PMF.pure_map]
  exact uniform_table_setups fun A DU => (𝒰 P.Offset).bind fun D₀ => (𝒰 P.Offset).bind fun D₁ =>
    (samplePi keyS).eval.bind fun kc => (samplePi encS).eval.bind fun ec =>
      PMF.pure ((b, K, r, Δ₀), A, DU, D₀, D₁, kc, ec)

omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.OutSalt] in
/-- **`dec_correct` on the law of its coins**: for every choice of branches `b`, plaintexts `μ`
and opposite keys `other`, the decryption of branch `bᵢ` fails with probability at most
`S.decFail`. -/
theorem innerLaw_le (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (b : P.Row → ZMod 2) (μ : P.Row → ZMod 2 → P.L) (other : P.Row → P.Key) :
    ((innerLaw encS keyS).toOuterMeasure
      {y | DecFails b μ other y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2}).toReal ≤
      S.decFail := by
  classical
  rw [toReal_toOuterMeasure_eq_average]
  simp only [innerLaw, average_bind, average_pure, average_uniform, average_samplePi, hk, he]
  simp only [Set.mem_ofPred_eq, DecFails]
  convert S.dec_correct b μ other

/-- **The decoding-failure event of step 1 has probability at most `S.decFail`**, on the draws of
the hybrids (`Params.Sound.dec_correct`). -/
theorem decBad_le (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw) :
    ((drawAll P encS keyS H).eval.toOuterMeasure {d | DecBad H d}).toReal ≤ S.decFail := by
  have hset : {d | DecBad H d} = proj ⁻¹' BadSet := Set.ext fun d => decBad_iff S.pad_two d
  rw [hset, ← PMF.toOuterMeasure_map_apply, drawAll_map_proj]
  refine toReal_bind_le _ _ _ fun b => toReal_bind_le _ _ _ fun K => toReal_bind_le _ _ _ fun r =>
    toReal_bind_le _ _ _ fun Δ₀ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact innerLaw_le encS keyS S hk he b (fun i a => r i + a • Δ₀.1) (fun i => K i (b i + 1))

/-! ### Step 1 -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 1** (`h0 → h1`): the hybrids with the decrypted labels and with the true labels put
probabilities within `S.decFail` on every event, for every program and every state of its wires. -/
theorem step1P (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (E : Set α) :
    |(((POuter P encS keyS H (PCfg.h0 P)).run Y ρ).toOuterMeasure E).toReal -
        (((POuter P encS keyS H (PCfg.h1 P)).run Y ρ).toOuterMeasure E).toReal| ≤ S.decFail :=
  step1_le_of H encS keyS hfmt (decBad_le encS keyS H S hk he) Y ρ E

/-- **Step 1 in the environment form of `PassiveCase`**: with the adversary, lifted past the party
port, in front of the two hybrids. -/
theorem step1P_env (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (E : Set α) :
    |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (POuter P encS keyS H (PCfg.h0 P))).run Z ρ).toOuterMeasure E).toReal -
      (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (POuter P encS keyS H (PCfg.h1 P))).run Z ρ).toOuterMeasure E).toReal| ≤ S.decFail := by
  rw [QMachine.run_comp, QMachine.run_comp]
  exact step1P encS keyS H S hk he hfmt _ _ E

end EchoOT.BatchOTq.Passive.Dec
