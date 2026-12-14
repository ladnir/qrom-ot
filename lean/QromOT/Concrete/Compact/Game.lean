import QromOT.Concrete.Compact.BCH
import QromOT.Concrete.Compact.Switch
import QromOT.Security.Reduction.MLWE

/-!
# The one-challenge module-LWE game for the 647,525-byte instance

The distributional key switch is lifted to the cslib quantum game against any
distinguisher. The abort terms cancel. The reduction retains the distinguisher's
register, including its reference, and passes every reply through the same block map.
-/

noncomputable section

namespace QromOT.BatchOT.Soft169

abbrev profile := batchWith BCH.encode BCH.decode

namespace Game

open BatchOTq Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod pi pi_apply pi_map pi_bind
  pi_uniformOfFintype uniformOfFintype_bind_map uniformOfFintype_map_equiv)
open Cslib.Crypto.Protocols.UC.Quantum.Extraction (liftReply replyMap)
open BatchOTq.Final (samplePi_eval_pi keyWorld_run_eq_bind simulate_wireMap_replyMap map_prodMap_id'
  isQueryBounded_liftReply abs_toReal_affine)
open Matrix
open scoped NNReal ENNReal

abbrev Symbols (k : ℕ) := Fin k → Fin 512 → Fin 11
abbrev shortOf (k : ℕ) := short (m := k)

theorem shortOf_law (k : ℕ) :
    (uniformOfFintype (Symbols k)).map (shortOf k) = Switch.errors k := rfl

/-- The coins of one real block: the pivot, the matrix, and the bit pairs of the two errors. -/
abbrev BlockCoins : Type := Switch.M22 × Switch.M32 × Symbols 2 × Symbols 3

/-- One real block `(C, D, C S + e_v, D S + e_w)` for the secret `S`, from its coins. -/
noncomputable def realBlock (S : Switch.V2) (x : BlockCoins) : Switch.Block :=
  (x.1, x.2.1, x.1 *ᵥ S + shortOf 2 x.2.2.1, x.2.1 *ᵥ S + shortOf 3 x.2.2.2)

/-- **The real module-LWE challenge**: one uniform secret `S ∈ R²`, then 169 independent real
blocks of five samples for `S`. -/
noncomputable def mlweRealS : ProbComp Switch.Challenge845 := do
  let S ← ProbComp.uniform Switch.V2
  let x ← ProbComp.uniform (Fin 169 → BlockCoins)
  return fun i => realBlock S (x i)

/-- A real block for `S` is the image of uniform coins. -/
theorem blockSampleReal_eq (S : Switch.V2) :
    Switch.blockSampleReal S = (uniformOfFintype BlockCoins).map (realBlock S) := by
  rw [← uniformOfFintype_prod Switch.M22 (Switch.M32 × Symbols 2 × Symbols 3),
    ← uniformOfFintype_prod Switch.M32 (Symbols 2 × Symbols 3),
    ← uniformOfFintype_prod (Symbols 2) (Symbols 3)]
  simp only [Switch.blockSampleReal, Switch.realSample, ← shortOf_law, PMF.map_bind,
    PMF.bind_map, PMF.map_comp, Function.comp_def, realBlock]

/-- **`mlweRealS` samples `Switch.realChallenge`.** -/
theorem mlweRealS_eval : mlweRealS.eval = Switch.realChallenge := by
  simp only [mlweRealS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [Switch.realChallenge]
  refine congrArg _ (funext fun S => ?_)
  simp only [blockSampleReal_eq]
  rw [pi_map, pi_uniformOfFintype, ← PMF.bind_pure_comp]
  rfl

/-- The uniform challenge sampler samples `Switch.uniformChallenge`. -/
theorem mlweUniformS_eval :
    (ProbComp.uniform Switch.Challenge845).eval = Switch.uniformChallenge :=
  ProbComp.eval_uniform _

/-! ### The game -/

/-- A world of the module-LWE game: the challenge, drawn at `init` by `law`, returned by the port
`challenge` (the key game's port), as `BatchOTq.Sender.keyWorld`. -/
noncomputable def mlweWorld (law : ProbComp Switch.Challenge845) :
    QWorld (fun _ _ => Empty) (fun _ : BatchOTq.Sender.KeyQ => Switch.Challenge845) where
  O _ := Empty
  machine _ :=
    { State := Switch.Challenge845
      init := law
      handle := fun _ ch => pure (ch, ch) }

/-- **The single-challenge rank-2 module-LWE game with 845 samples**: left real
(`Switch.realChallenge`), right uniform. -/
noncomputable def MLWEGame : QGame where
  ι := BatchOTq.Sender.KeyQ
  spec := fun _ => Switch.Challenge845
  L := fun _ _ => Empty
  left := mlweWorld mlweRealS
  right := mlweWorld (ProbComp.uniform Switch.Challenge845)

/-! ### The laws of the key game at `profile` -/

private theorem keys (A : Switch.M32) :
    (uniformOfFintype KeyCoins).map (fun c => (A,profile.pubKey A c)) =
      (Switch.errors 2).bind (fun s => (Switch.errors 3).map fun e => (A,A *ᵥ s + e)) := by
  change (uniformOfFintype (Symbols 2 × Symbols 3)).map
      (fun c => (A,A *ᵥ short c.1 + short c.2)) = _
  rw [← uniformOfFintype_prod (Symbols 2) (Symbols 3)]
  simp only [PMF.map_bind, Switch.errors, PMF.bind_map, PMF.map_comp, Function.comp_def]


private theorem key_law :
    (uniformOfFintype Switch.M32).bind (fun A => profile.keyLaw.map fun c => (A,profile.pubKey A c)) =
      Switch.keyReal := congrArg _ (funext fun A => keys A)

/-- **The real key challenge at `profile` is `Switch.realKeys`**, for every sampler of the key
law. -/
theorem keyReal_eval (keyS : ProbComp profile.KeyCoins) (hk : keyS.eval = profile.keyLaw) :
    (BatchOTq.Sender.keyReal profile keyS).eval = Switch.realKeys := by
  have h : Switch.realKeys = (uniformOfFintype (Fin 169 → Switch.M32)).bind fun A =>
      (pi fun _ : Fin 169 => profile.keyLaw).map fun kc i => (A i, profile.pubKey (A i) (kc i)) := by
    let pk := fun (A : Switch.M32) (c : KeyCoins) => (A,A *ᵥ short c.1 + short c.2)
    rw [Switch.realKeys, ← key_law]
    change (pi fun _ : Fin 169 => (uniformOfFintype Switch.M32).bind fun A =>
      (uniformOfFintype KeyCoins).map (pk A)) =
      (uniformOfFintype (Fin 169 → Switch.M32)).bind fun A =>
        (pi fun _ : Fin 169 => uniformOfFintype KeyCoins).map fun c i => pk (A i) (c i)
    rw [pi_bind, pi_uniformOfFintype]
    refine congrArg _ (funext fun A => ?_)
    rw [pi_map]
  simp only [BatchOTq.Sender.keyReal, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    samplePi_eval_pi, hk]
  refine Eq.trans ?_ h.symm
  exact congrArg _ (funext fun A => PMF.bind_pure_comp _ _)

/-- **The uniform key challenge at `profile` is `Switch.uniformKeys`.** -/
theorem keyUniform_eval : (BatchOTq.Sender.keyUniform profile).eval = Switch.uniformKeys := by
  have h : ((uniformOfFintype (Fin 169 → Switch.M32)).bind fun A =>
      (uniformOfFintype (Fin 169 → Switch.V3)).map fun K => fun i => (A i, K i)) =
        Switch.uniformKeys := by
    rw [uniformOfFintype_bind_map]
    exact uniformOfFintype_map_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
  simp only [BatchOTq.Sender.keyUniform, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  refine Eq.trans ?_ h
  exact congrArg _ (funext fun A => PMF.bind_pure_comp _ _)

/-! ### Key worlds are mixtures of fixed-key worlds -/

/-- The run of a program against the key world of `profile` with the fixed challenge `K`. -/
noncomputable def keyRun (κ : ℕ) {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (fun _ => Empty) (BatchOTq.Sender.KeySpec profile)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (K : Switch.KeyInstances) : PMF α :=
  (BatchOTq.Sender.keyWorld profile (pure K) κ).run Y ρ

/-! ### The switch -/

/-- The fixed challenge handed over when some pivot is singular. -/
noncomputable def K₀ : CorruptSender.Lattice.Challenge profile :=
  fun _ => ((0 : Matrix (Fin 3) (Fin 2) Ring.R), (0 : Fin 3 → Ring.R))

/-- **The key switch**: the block map on each of the 169 blocks, or `K₀` if some pivot is
singular. -/
@[irreducible] noncomputable def swK (ch : Switch.Challenge845) :
    CorruptSender.Lattice.Challenge profile :=
  (Switch.switch ch).getD K₀

theorem swK_eq (ch : Switch.Challenge845) : swK ch = (Switch.switch ch).getD K₀ := by
  unfold swK
  rfl

/-- **The switched distinguisher** (`D ∘ switch`): a key-game distinguisher `D` as a module-LWE
distinguisher, with the same register and initial state, every reply of the port passed through
`swK`. -/
noncomputable def switchDist
    (D : QEnvironmentOn (fun _ (_ : BatchOTq.Sender.KeyQ) => Empty) (BatchOTq.Sender.KeySpec profile)) :
    QEnvironmentOn MLWEGame.L MLWEGame.spec where
  Reg := D.Reg
  wires := D.wires
  init := D.init
  prog κ z := liftReply (fun _ => swK) (D κ z)

/-- A machine calling the key game, with every reply of the key game passed through `swK`: a
machine calling the module-LWE game. -/
noncomputable def switchMachine {O ιE : Type} {LE : ιE → Type} {E : ιE → Type}
    (M : QMachine O (fun _ : BatchOTq.Sender.KeyQ => Empty) (BatchOTq.Sender.KeySpec profile) LE E) :
    QMachine O (fun _ : BatchOTq.Sender.KeyQ => Empty) (fun _ : BatchOTq.Sender.KeyQ => Switch.Challenge845)
      LE E where
  State := M.State
  init := M.init
  handle q := fun s => liftReply (fun _ => swK) ((M.handle q).run s)

/-- **The switched reduction**: a reduction to the key game at `profile` as a reduction to
`MLWEGame`, every activation with its key-game replies passed through `swK`. -/
noncomputable def switchRed {n : ℕ} {keyS : ProbComp profile.KeyCoins} {ι : Type}
    {L : ℕ → ι → Type} {S : ι → Type} (R : QReduction n (BatchOTq.Sender.KeyGame profile keyS) L S) :
    QReduction n MLWEGame L S where
  Reg := R.Reg
  wires := R.wires
  machine κ C := switchMachine (R κ C)

/-- **Linking against the switched machine** is linking against the machine with the replies of
the key game passed through `swK`. -/
theorem host_link_switchMachine {O ιE : Type} {LE : ιE → Type} {E : ιE → Type}
    (M : QMachine O (fun _ : BatchOTq.Sender.KeyQ => Empty) (BatchOTq.Sender.KeySpec profile) LE E) (WZ : Type)
    {α : Type} (Y : ProbOracleComp (QPorts WZ LE E) α) :
    ((switchMachine M).host WZ).link Y = liftReply (fun _ => swK) ((M.host WZ).link Y) := by
  refine Machine.link_simulate ((switchMachine M).host WZ) (M.host WZ) id
    (replyMap fun _ => swK) (id_map _).symm (fun q s => ?_) Y
  refine Eq.trans ?_ (map_prodMap_id' _).symm
  rcases q with op | ⟨i, e⟩
  · refine (QMachine.host_handle_inl (switchMachine M) WZ op s).trans ?_
    rw [QMachine.host_handle_inl, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · refine (QMachine.host_handle_inr (switchMachine M) WZ i e s).trans ?_
    rw [QMachine.host_handle_inr]
    change ProbOracleComp.simulate (wireMap (resolve e))
        (ProbOracleComp.simulate (replyMap fun _ => swK) ((M.handle i).run s)) = _
    rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    exact congrArg (fun h => ProbOracleComp.simulate h ((M.handle i).run s))
      (funext fun x => simulate_wireMap_replyMap _ _ x)

/-- **The switched reduction, linked, is the switched linked environment.** -/
theorem adv_linkWith_switchRed {n : ℕ} {keyS : ProbComp profile.KeyCoins} {ι : Type}
    {L : ℕ → ι → Type} {S : ι → Type} (Z : QEnvironmentOn L S)
    (R : QReduction n (BatchOTq.Sender.KeyGame profile keyS) L S) (C : Finset (Fin n)) (κ : ℕ)
    (z : List Bool) :
    MLWEGame.adv (Z.linkWith (switchRed R) C) κ z =
      MLWEGame.adv (switchDist (Z.linkWith R C)) κ z := by
  have h : (Z.linkWith (switchRed R) C) κ z = (switchDist (Z.linkWith R C)) κ z :=
    host_link_switchMachine (R κ C) (Z.Reg κ) (Z κ z)
  unfold QGame.adv QWorld.dist
  rw [h]
  rfl

/-- **The switched machine has the budget of the machine.** -/
theorem switchMachine_isBounded {O ιE : Type} {LE : ιE → Type} {E : ιE → Type}
    {M : QMachine O (fun _ : BatchOTq.Sender.KeyQ => Empty) (BatchOTq.Sender.KeySpec profile) LE E} {t : ℕ}
    (h : M.IsBounded t) : (switchMachine M).IsBounded t :=
  ⟨h.1, fun q s => isQueryBounded_liftReply _ (h.2 q s)⟩

/-! ### The advantage relation -/

/-- **The module-LWE world against the switched program** is the mixture, over the challenge, of
the key worlds with the switched challenge fixed. -/
theorem mlweWorld_run_liftReply (law : ProbComp Switch.Challenge845) (κ : ℕ) {WZ : Type}
    [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (fun _ => Empty) (BatchOTq.Sender.KeySpec profile)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (mlweWorld law κ).run (liftReply (fun _ => swK) Y) ρ =
      law.eval.bind fun ch => keyRun κ Y ρ (swK ch) := by
  rw [← Extraction.run_mapReply]
  refine (QMachine.run_eq_of_map
    ((mlweWorld law κ).mapReply (E' := BatchOTq.Sender.KeySpec profile) fun _ => swK)
    (BatchOTq.Sender.keyWorld profile (swK <$> law) κ) swK
    (ProbComp.eval_map _ _) (fun _ s => by
      show (fun x => (x.1, swK x.2)) <$> ((fun x => (swK x.1, x.2)) <$>
        (pure (s, s) : ProbOracleComp _ _)) = pure (swK s, swK s)
      rw [map_pure, map_pure])
    _ _).trans ?_
  refine (keyWorld_run_eq_bind _ κ Y ρ).trans ?_
  rw [ProbComp.eval_map, PMF.bind_map]
  rfl

/-- The success probability of a switched mixture: the abort mass on `K₀`, plus `pivotProb¹⁶⁹`
times the mixture over the conditional law `L`. -/
theorem switch_bind_apply (μ : PMF Switch.Challenge845) (L : PMF Switch.KeyInstances)
    (hμ : ∀ K, (μ.map Switch.switch) (some K) = Switch.pivotProb ^ 169 * L K)
    (h : Switch.KeyInstances → PMF Bool) (b : Bool) :
    ((μ.map Switch.switch).bind fun o => h (o.getD K₀)) b =
      (μ.map Switch.switch) none * h K₀ b + Switch.pivotProb ^ 169 * (L.bind h) b := by
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_option, tsum_fintype]
  simp only [hμ, mul_assoc, Finset.mul_sum]
  rfl

/-- **The probability that all 169 pivots are invertible**, `pivotProb ^ 169`. -/
noncomputable def pivotSucc : ℝ≥0 := (Switch.pivotProb ^ 169).toNNReal

theorem coe_pivotSucc : (pivotSucc : ℝ) = (Switch.pivotProb ^ 169).toReal := rfl

/-- **The advantage relation**: for every key-game distinguisher `D`, the switched distinguisher
has exactly `pivotSucc` times its advantage against the module-LWE game. The abort terms cancel:
both worlds abort with the same probability and then hand `D` the same `K₀`. -/
theorem mlweGame_adv_switchDist (keyS : ProbComp profile.KeyCoins)
    (hk : keyS.eval = profile.keyLaw)
    (D : QEnvironmentOn (BatchOTq.Sender.KeyGame profile keyS).L (BatchOTq.Sender.KeyGame profile keyS).spec)
    (κ : ℕ) (z : List Bool) :
    MLWEGame.adv (switchDist D) κ z = pivotSucc * (BatchOTq.Sender.KeyGame profile keyS).adv D κ z := by
  have hL : (MLWEGame.left κ).run ((switchDist D) κ z) ((switchDist D).init κ z) =
      (Switch.realChallenge.map Switch.switch).bind fun o =>
        keyRun κ (D κ z) (D.init κ z) (o.getD K₀) := by
    refine (mlweWorld_run_liftReply mlweRealS κ (D κ z) (D.init κ z)).trans ?_
    rw [mlweRealS_eval, PMF.bind_map]
    simp only [swK_eq]
    rfl
  have hR : (MLWEGame.right κ).run ((switchDist D) κ z) ((switchDist D).init κ z) =
      (Switch.uniformChallenge.map Switch.switch).bind fun o =>
        keyRun κ (D κ z) (D.init κ z) (o.getD K₀) := by
    refine (mlweWorld_run_liftReply _ κ (D κ z) (D.init κ z)).trans ?_
    rw [mlweUniformS_eval, PMF.bind_map]
    simp only [swK_eq]
    rfl
  have kL : ((BatchOTq.Sender.KeyGame profile keyS).left κ).run (D κ z) (D.init κ z) =
      Switch.realKeys.bind (keyRun κ (D κ z) (D.init κ z)) := by
    refine (keyWorld_run_eq_bind _ κ (D κ z) (D.init κ z)).trans ?_
    rw [keyReal_eval keyS hk]
    rfl
  have kR : ((BatchOTq.Sender.KeyGame profile keyS).right κ).run (D κ z) (D.init κ z) =
      Switch.uniformKeys.bind (keyRun κ (D κ z) (D.init κ z)) := by
    refine (keyWorld_run_eq_bind _ κ (D κ z) (D.init κ z)).trans ?_
    rw [keyUniform_eval]
    rfl
  apply NNReal.eq
  simp only [QGame.adv, QWorld.dist, NNReal.coe_mul, Game.coe_advantage, Game.coe_succProbability]
  rw [hL, hR, kL, kR, switch_bind_apply _ _ Switch.switch_real,
    switch_bind_apply _ _ Switch.switch_uniform, Switch.switch_none_eq.1, coe_pivotSucc]
  exact abs_toReal_affine _ _ _ _ _ (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    (ENNReal.pow_ne_top Switch.pivotProb_ne_top) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- A uniform pivot is invertible with probability at most `1`. -/
theorem pivotProb_le_one : Switch.pivotProb ≤ 1 := by
  rw [Switch.pivotProb]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast Finset.card_le_univ _

theorem pivotSucc_le_one : pivotSucc ≤ 1 := by
  rw [pivotSucc, ← ENNReal.toNNReal_one]
  exact ENNReal.toNNReal_mono ENNReal.one_ne_top (pow_le_one₀ zero_le pivotProb_le_one)

theorem pivotSucc_ne_zero : pivotSucc ≠ 0 := by
  rw [pivotSucc, Ne, ENNReal.toNNReal_eq_zero_iff, not_or]
  exact ⟨pow_ne_zero _ Switch.pivotProb_ne_zero, ENNReal.pow_ne_top Switch.pivotProb_ne_top⟩

/-- **The key-game advantage is the module-LWE advantage divided by `pivotSucc`** (the paper's
`α⁻¹⁶⁹ η₈₄₅`). -/
theorem keyGame_adv_eq_div (keyS : ProbComp profile.KeyCoins) (hk : keyS.eval = profile.keyLaw)
    (D : QEnvironmentOn (BatchOTq.Sender.KeyGame profile keyS).L (BatchOTq.Sender.KeyGame profile keyS).spec)
    (κ : ℕ) (z : List Bool) :
    (BatchOTq.Sender.KeyGame profile keyS).adv D κ z = MLWEGame.adv (switchDist D) κ z / pivotSucc := by
  rw [eq_div_iff pivotSucc_ne_zero, mlweGame_adv_switchDist keyS hk, mul_comm]

/-- **The additive form**: the key-game advantage is at most the module-LWE advantage plus the
pivot failure probability `1 - pivotSucc`. -/
theorem keyGame_adv_le (keyS : ProbComp profile.KeyCoins) (hk : keyS.eval = profile.keyLaw)
    (D : QEnvironmentOn (BatchOTq.Sender.KeyGame profile keyS).L (BatchOTq.Sender.KeyGame profile keyS).spec)
    (κ : ℕ) (z : List Bool) :
    (BatchOTq.Sender.KeyGame profile keyS).adv D κ z ≤
      MLWEGame.adv (switchDist D) κ z + (1 - pivotSucc) := by
  rw [mlweGame_adv_switchDist keyS hk]
  have h1 : (BatchOTq.Sender.KeyGame profile keyS).adv D κ z ≤ 1 := Game.advantage_le_one _ _
  calc (BatchOTq.Sender.KeyGame profile keyS).adv D κ z =
        pivotSucc * (BatchOTq.Sender.KeyGame profile keyS).adv D κ z +
          (1 - pivotSucc) * (BatchOTq.Sender.KeyGame profile keyS).adv D κ z := by
        rw [← add_mul, add_tsub_cancel_of_le pivotSucc_le_one, one_mul]
    _ ≤ pivotSucc * (BatchOTq.Sender.KeyGame profile keyS).adv D κ z + (1 - pivotSucc) * 1 :=
        add_le_add le_rfl (by gcongr)
    _ = _ := by rw [mul_one]

/-- **One pivot is invertible with probability `α = ((1 - Q⁻¹)(1 - Q⁻²))²`**, `Q = 9901²⁵⁶`
(`Switch.pivot_fraction`; the paper's `α`). -/
theorem pivotProb_toReal :
    Switch.pivotProb.toReal =
      ((1 - 1 / (9901 : ℝ) ^ 256) * (1 - 1 / ((9901 : ℝ) ^ 256) ^ 2)) ^ 2 := by
  rw [Switch.pivot_fraction.2.2, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have h1 : 1 ≤ (Ring.q ^ 256) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have h2 : Ring.q ^ 256 ≤ (Ring.q ^ 256) ^ 2 := Nat.le_self_pow (by norm_num) _
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  have hQ : (9901 : ℝ) ^ 256 ≠ 0 := by positivity
  field_simp

/-- **All 169 pivots are invertible with probability `α¹⁶⁹`.** -/
theorem pivotSucc_toReal :
    (pivotSucc : ℝ) =
      (((1 - 1 / (9901 : ℝ) ^ 256) * (1 - 1 / ((9901 : ℝ) ^ 256) ^ 2)) ^ 2) ^ 169 := by
  rw [coe_pivotSucc, ENNReal.toReal_pow, pivotProb_toReal]

end Game
end QromOT.BatchOT.Soft169
