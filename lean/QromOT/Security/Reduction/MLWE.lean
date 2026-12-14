/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import QromOT.Security.Reduction.Headline
import CslibFrontier.Crypto.Protocols.UC.Quantum.ExtractableOracle

/-!
# The headline at `batch169` up to single-challenge Module-LWE

The headline `batchOT_realizes_batch169` names the 169-key game `KeyGame batch169 keyS169`: 169
independent pairs `(Aᵢ, Pᵢ)`, each with its own matrix. The paper's assumption is one rank-2
module-LWE challenge with a single uniform secret and `845 = 169 · 5` samples. `KeySwitch.lean`
proves the distributional switch between the two (`KeySwitch.switch`, `switch_real`,
`switch_uniform`, `switch_none_eq`). This file turns it into a game reduction and composes it with
the headline.

* **The game.** `MLWEGame` has the classical port `challenge` of the key game. Its left world draws
  the real challenge `KeySwitch.realChallenge` at `init` (sampler `mlweRealS`), its right world a
  uniform `Challenge845`; `challenge` returns the draw.
* **The switch.** `swK ch` is `KeySwitch.switch ch`, the block map `(C, D, v, w) ↦ (-D C⁻¹,
  w - D C⁻¹ v)` on each block, or the fixed `K₀` if some pivot `C` is singular. A key-game
  distinguisher `D` becomes the module-LWE distinguisher `switchDist D` ("`D ∘ switch`"): the same
  register and program, every reply of the port passed through `swK` (cslib's `liftReply`). A
  reduction `R` to the key game becomes the reduction `switchRed R` to `MLWEGame`: every activation
  of `R` with its replies passed through `swK`. Linked below an environment, it is `switchDist` of
  the linked environment (`adv_linkWith_switchRed`), and it has the budgets of `R`
  (`switchMachine_isBounded`).
* **The advantage relation is an identity** (`mlweGame_adv_switchDist`):

  `MLWEGame.adv (switchDist D) κ z = pivotSucc · (KeyGame batch169 keyS).adv D κ z`,

  with `pivotSucc = pivotProb¹⁶⁹` the probability that all 169 pivots are invertible. On success
  the switch outputs `realKeys` resp. `uniformKeys` with weight `pivotSucc` (`switch_real`,
  `switch_uniform`); on failure both worlds hand `D` the same `K₀` with the same probability
  (`switch_none_eq`), so the abort terms cancel exactly and no additive abort term is left. Hence
  `KeyGame.adv D = MLWEGame.adv (switchDist D) / pivotSucc` (`keyGame_adv_eq_div`), which is the
  paper's `α⁻¹⁶⁹ η₈₄₅`.
* **The headline corollary.** `QEmulatesUpTo` bounds the advantage by `ε + Σ adv`, additively, so
  the factor `1/pivotSucc` cannot multiply the game term there. It is converted instead: since an
  advantage is at most `1`, `KeyGame.adv D ≤ MLWEGame.adv (switchDist D) + (1 - pivotSucc)`
  (`keyGame_adv_le`), and `1 - pivotSucc` is added to the error. This gives
  `batchOT_realizes_batch169_mlwe`, a full `QRealizesUpTo` with the single game `MLWEGame` and the
  reduction `switchRed (redC …)`, the same simulators and the same overheads. The pointwise
  corollary `batchOT_batch169_mlwe_le_div` keeps the multiplicative form,
  `qAdvantage ≤ ε169 + MLWEGame.adv (…) / pivotSucc`, without the additive loss.
* **Numbers** (`pivotProb_toReal`, `pivotSucc_toReal`, `one_sub_pivotSucc_le`). With
  `Q = 65437²⁵⁶`, one pivot is invertible with probability `α = ((1 - Q⁻¹)(1 - Q⁻²))²` (the paper's
  `α`, from `KeySwitch.pivot_fraction`), `pivotSucc = α¹⁶⁹`, and
  `1 - pivotSucc ≤ 676/Q ≤ 2⁻⁴⁰⁸⁵`.

`Final/Headline.lean` is not a module, so neither is this file.

## Main definitions

* `mlweRealS`, `mlweWorld`, `MLWEGame`: the single-challenge module-LWE game.
* `K₀`, `swK`, `switchDist`, `switchMachine`, `switchRed`: the switch as a distinguisher map and as
  a reduction map.
* `pivotSucc`: `pivotProb ^ 169`, in `ℝ≥0`.

## Main results

* `mlweRealS_eval`, `keyReal169_eval`, `keyUniform169_eval`: the laws of the worlds.
* `mlweGame_adv_switchDist`, `keyGame_adv_eq_div`, `keyGame_adv_le`: the advantage relation.
* `adv_linkWith_switchRed`, `switchMachine_isBounded`: `switchRed` is `switchDist` of the link and
  keeps the budgets.
* `batchOT_realizes_batch169_mlwe`: the headline with the game `MLWEGame`.
* `batchOT_batch169_mlwe_le_div`: the pointwise corollary with the factor `1 / pivotSucc`.
* `pivotProb_toReal`, `pivotSucc_toReal`, `one_sub_pivotSucc_le`: the numbers.
-/

namespace QromOT.BatchOTq.Final

open QromOT.BatchOT QromOT.BatchOT.Instance QromOT.BatchOTq
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Final.Batch169
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod pi pi_apply pi_map pi_bind
  pi_uniformOfFintype uniformOfFintype_bind_map uniformOfFintype_map_equiv)
open Cslib.Crypto.Protocols.UC.Quantum.Extraction (liftReply replyMap)
open Matrix
open scoped NNReal ENNReal

/-! ### The module-LWE challenge sampler -/

/-- The `CBD₁` vector of `k` ring elements read off pairs of fair bits. -/
noncomputable def cbdOf (k : ℕ) (u : BitPairs k) : Fin k → Ring512.R := ternVec (ternOf k u)

/-- Uniform bit pairs give `CBD₁` vectors. -/
theorem cbdOf_law (k : ℕ) :
    (uniformOfFintype (BitPairs k)).map (cbdOf k) = KeySwitch.cbdVec k := by
  rw [show cbdOf k = ternVec ∘ ternOf k from rfl, ← PMF.map_comp, uniform_map_ternOf, ternPi_map]

/-- The coins of one real block: the pivot, the matrix, and the bit pairs of the two errors. -/
abbrev BlockCoins : Type := KeySwitch.M22 × KeySwitch.M32 × BitPairs 2 × BitPairs 3

/-- One real block `(C, D, C S + e_v, D S + e_w)` for the secret `S`, from its coins. -/
noncomputable def realBlock (S : KeySwitch.V2) (x : BlockCoins) : KeySwitch.Block :=
  (x.1, x.2.1, x.1 *ᵥ S + cbdOf 2 x.2.2.1, x.2.1 *ᵥ S + cbdOf 3 x.2.2.2)

/-- **The real module-LWE challenge**: one uniform secret `S ∈ R²`, then 169 independent real
blocks of five samples for `S`. -/
noncomputable def mlweRealS : ProbComp KeySwitch.Challenge845 := do
  let S ← ProbComp.uniform KeySwitch.V2
  let x ← ProbComp.uniform (Fin 169 → BlockCoins)
  return fun i => realBlock S (x i)

/-- A real block for `S` is the image of uniform coins. -/
theorem blockSampleReal_eq (S : KeySwitch.V2) :
    KeySwitch.blockSampleReal S = (uniformOfFintype BlockCoins).map (realBlock S) := by
  rw [← uniformOfFintype_prod KeySwitch.M22 (KeySwitch.M32 × BitPairs 2 × BitPairs 3),
    ← uniformOfFintype_prod KeySwitch.M32 (BitPairs 2 × BitPairs 3),
    ← uniformOfFintype_prod (BitPairs 2) (BitPairs 3)]
  simp only [KeySwitch.blockSampleReal, KeySwitch.realSample, ← cbdOf_law, PMF.map_bind,
    PMF.bind_map, PMF.map_comp, Function.comp_def, realBlock]

/-- **`mlweRealS` samples `KeySwitch.realChallenge`.** -/
theorem mlweRealS_eval : mlweRealS.eval = KeySwitch.realChallenge := by
  simp only [mlweRealS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [KeySwitch.realChallenge]
  refine congrArg _ (funext fun S => ?_)
  simp only [blockSampleReal_eq]
  rw [pi_map, pi_uniformOfFintype, ← PMF.bind_pure_comp]
  rfl

/-- The uniform challenge sampler samples `KeySwitch.uniformChallenge`. -/
theorem mlweUniformS_eval :
    (ProbComp.uniform KeySwitch.Challenge845).eval = KeySwitch.uniformChallenge :=
  ProbComp.eval_uniform _

/-! ### The game -/

/-- A world of the module-LWE game: the challenge, drawn at `init` by `law`, returned by the port
`challenge` (the key game's port), as `Sender.keyWorld`. -/
noncomputable def mlweWorld (law : ProbComp KeySwitch.Challenge845) :
    QWorld (fun _ _ => Empty) (fun _ : Sender.KeyQ => KeySwitch.Challenge845) where
  O _ := Empty
  machine _ :=
    { State := KeySwitch.Challenge845
      init := law
      handle := fun _ ch => pure (ch, ch) }

/-- **The single-challenge rank-2 module-LWE game with 845 samples**: left real
(`KeySwitch.realChallenge`), right uniform. -/
noncomputable def MLWEGame : QGame where
  ι := Sender.KeyQ
  spec := fun _ => KeySwitch.Challenge845
  L := fun _ _ => Empty
  left := mlweWorld mlweRealS
  right := mlweWorld (ProbComp.uniform KeySwitch.Challenge845)

/-! ### The laws of the key game at `batch169` -/

/-- Independent draws of `keyS` have the product law. -/
theorem samplePi_eval_pi {ι α : Type} [Fintype ι] [Finite α] (S : ProbComp α) :
    (samplePi (ι := ι) S).eval = pi fun _ => S.eval := by
  ext x
  rw [Receiver.Rows.samplePi_eval, pi_apply]

/-- **The real key challenge at `batch169` is `KeySwitch.realKeys`**, for every sampler of the key
law. -/
theorem keyReal169_eval (keyS : ProbComp batch169.KeyCoins) (hk : keyS.eval = batch169.keyLaw) :
    (Sender.keyReal batch169 keyS).eval = KeySwitch.realKeys := by
  have h : KeySwitch.realKeys = (uniformOfFintype (Fin 169 → KeySwitch.M32)).bind fun A =>
      (pi fun _ : Fin 169 => keyLaw).map fun kc i => (A i, pubKey (A i) (kc i)) := by
    rw [KeySwitch.realKeys, ← keyLaw_map_pubKey, pi_bind, pi_uniformOfFintype]
    refine congrArg _ (funext fun A => ?_)
    rw [pi_map]
  simp only [Sender.keyReal, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    samplePi_eval_pi, hk]
  refine Eq.trans ?_ h.symm
  exact congrArg _ (funext fun A => PMF.bind_pure_comp _ _)

/-- **The uniform key challenge at `batch169` is `KeySwitch.uniformKeys`.** -/
theorem keyUniform169_eval : (Sender.keyUniform batch169).eval = KeySwitch.uniformKeys := by
  have h : ((uniformOfFintype (Fin 169 → KeySwitch.M32)).bind fun A =>
      (uniformOfFintype (Fin 169 → KeySwitch.V3)).map fun K => fun i => (A i, K i)) =
        KeySwitch.uniformKeys := by
    rw [uniformOfFintype_bind_map]
    exact uniformOfFintype_map_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
  simp only [Sender.keyUniform, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  refine Eq.trans ?_ h
  exact congrArg _ (funext fun A => PMF.bind_pure_comp _ _)

/-! ### Key worlds are mixtures of fixed-key worlds -/

/-- **A key world is the mixture of the worlds with a fixed challenge**, over its law. -/
theorem keyWorld_run_eq_bind {P : Params} [Nonempty P.RowPub]
    (law : ProbComp (CorruptSender.Lattice.Challenge P)) (κ : ℕ) {WZ : Type} [Wires WZ]
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (fun _ => Empty) (Sender.KeySpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Sender.keyWorld P law κ).run Y ρ =
      law.eval.bind fun K => (Sender.keyWorld P (pure K) κ).run Y ρ := by
  rw [QMachine.run_eq_bind]
  exact congrArg _ (funext fun K => (QMachine.run_of_init_pure
    (Sender.keyWorld P (pure (K : CorruptSender.Lattice.Challenge P)) κ) Y ρ K rfl).symm)

/-- The run of a program against the key world of `batch169` with the fixed challenge `K`. -/
noncomputable def keyRun (κ : ℕ) {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (fun _ => Empty) (Sender.KeySpec batch169)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (K : KeySwitch.KeyInstances) : PMF α :=
  (Sender.keyWorld batch169 (pure K) κ).run Y ρ

/-! ### The switch -/

/-- The fixed challenge handed over when some pivot is singular. -/
noncomputable def K₀ : CorruptSender.Lattice.Challenge batch169 :=
  fun _ => ((0 : Matrix (Fin 3) (Fin 2) Ring512.R), (0 : Fin 3 → Ring512.R))

/-- **The key switch**: the block map on each of the 169 blocks, or `K₀` if some pivot is
singular. -/
@[irreducible] noncomputable def swK (ch : KeySwitch.Challenge845) :
    CorruptSender.Lattice.Challenge batch169 :=
  (KeySwitch.switch ch).getD K₀

theorem swK_eq (ch : KeySwitch.Challenge845) : swK ch = (KeySwitch.switch ch).getD K₀ := by
  unfold swK
  rfl

/-- **The switched distinguisher** (`D ∘ switch`): a key-game distinguisher `D` as a module-LWE
distinguisher, with the same register and initial state, every reply of the port passed through
`swK`. -/
noncomputable def switchDist
    (D : QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec batch169)) :
    QEnvironmentOn MLWEGame.L MLWEGame.spec where
  Reg := D.Reg
  wires := D.wires
  init := D.init
  prog κ z := liftReply (fun _ => swK) (D κ z)

/-- A machine calling the key game, with every reply of the key game passed through `swK`: a
machine calling the module-LWE game. -/
noncomputable def switchMachine {O ιE : Type} {LE : ιE → Type} {E : ιE → Type}
    (M : QMachine O (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec batch169) LE E) :
    QMachine O (fun _ : Sender.KeyQ => Empty) (fun _ : Sender.KeyQ => KeySwitch.Challenge845)
      LE E where
  State := M.State
  init := M.init
  handle q := fun s => liftReply (fun _ => swK) ((M.handle q).run s)

/-- **The switched reduction**: a reduction to the key game at `batch169` as a reduction to
`MLWEGame`, every activation with its key-game replies passed through `swK`. -/
noncomputable def switchRed {n : ℕ} {keyS : ProbComp batch169.KeyCoins} {ι : Type}
    {L : ℕ → ι → Type} {S : ι → Type} (R : QReduction n (Sender.KeyGame batch169 keyS) L S) :
    QReduction n MLWEGame L S where
  Reg := R.Reg
  wires := R.wires
  machine κ C := switchMachine (R κ C)

/-- Renaming wires commutes with mapping replies, call by call. -/
theorem simulate_wireMap_replyMap {ιI : Type} {LI I I' : ιI → Type} {V V' : Type} (g : V ↪ V')
    (f : (i : ιI) → I i → I' i) (q : QOp V ⊕ (Σ i : ιI, LI i ↪ V)) :
    ProbOracleComp.simulate (wireMap g) (replyMap f q) =
      ProbOracleComp.simulate (replyMap f) (wireMap g q) := by
  rcases q with op | ⟨i, e⟩
  · simp only [replyMap, wireMap_inl, ProbOracleComp.simulate_query]
  · simp only [replyMap, wireMap_inr, ProbOracleComp.simulate_query, ProbOracleComp.simulate_map]

/-- Mapping a pair by the identities changes nothing. -/
theorem map_prodMap_id' {m : Type → Type} [Functor m] [LawfulFunctor m] {β σ : Type}
    (x : m (β × σ)) : Prod.map _root_.id _root_.id <$> x = x := by
  simp

/-- **Linking against the switched machine** is linking against the machine with the replies of
the key game passed through `swK`. -/
theorem host_link_switchMachine {O ιE : Type} {LE : ιE → Type} {E : ιE → Type}
    (M : QMachine O (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec batch169) LE E) (WZ : Type)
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
theorem adv_linkWith_switchRed {n : ℕ} {keyS : ProbComp batch169.KeyCoins} {ι : Type}
    {L : ℕ → ι → Type} {S : ι → Type} (Z : QEnvironmentOn L S)
    (R : QReduction n (Sender.KeyGame batch169 keyS) L S) (C : Finset (Fin n)) (κ : ℕ)
    (z : List Bool) :
    MLWEGame.adv (Z.linkWith (switchRed R) C) κ z =
      MLWEGame.adv (switchDist (Z.linkWith R C)) κ z := by
  have h : (Z.linkWith (switchRed R) C) κ z = (switchDist (Z.linkWith R C)) κ z :=
    host_link_switchMachine (R κ C) (Z.Reg κ) (Z κ z)
  unfold QGame.adv QWorld.dist
  rw [h]
  rfl

/-- A program with its replies mapped makes as many calls. -/
theorem isQueryBounded_liftReply {WZ ιE : Type} {LE E E' : ιE → Type} {α : Type}
    (f : (q : ιE) → E q → E' q) {Y : ProbOracleComp (QPorts WZ LE E') α} {k : ℕ}
    (hY : OracleComp.IsQueryBounded Y k) : OracleComp.IsQueryBounded (liftReply f Y) k := by
  induction hY with
  | pure a k => exact .pure a k
  | liftBind qq cont k _ ih =>
    rcases qq with j | (op | ⟨q, e⟩)
    · exact .liftBind (Sum.inl j) _ k ih
    · exact .liftBind (Sum.inr (Sum.inl op)) _ k ih
    · exact .liftBind (Sum.inr (Sum.inr ⟨q, e⟩)) _ k fun y => ih (f q y)

/-- **The switched machine has the budget of the machine.** -/
theorem switchMachine_isBounded {O ιE : Type} {LE : ιE → Type} {E : ιE → Type}
    {M : QMachine O (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec batch169) LE E} {t : ℕ}
    (h : M.IsBounded t) : (switchMachine M).IsBounded t :=
  ⟨h.1, fun q s => isQueryBounded_liftReply _ (h.2 q s)⟩

/-! ### The advantage relation -/

/-- **The module-LWE world against the switched program** is the mixture, over the challenge, of
the key worlds with the switched challenge fixed. -/
theorem mlweWorld_run_liftReply (law : ProbComp KeySwitch.Challenge845) (κ : ℕ) {WZ : Type}
    [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (fun _ => Empty) (Sender.KeySpec batch169)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (mlweWorld law κ).run (liftReply (fun _ => swK) Y) ρ =
      law.eval.bind fun ch => keyRun κ Y ρ (swK ch) := by
  rw [← Extraction.run_mapReply]
  refine (QMachine.run_eq_of_map
    ((mlweWorld law κ).mapReply (E' := Sender.KeySpec batch169) fun _ => swK)
    (Sender.keyWorld batch169 (swK <$> law) κ) swK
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
theorem switch_bind_apply (μ : PMF KeySwitch.Challenge845) (L : PMF KeySwitch.KeyInstances)
    (hμ : ∀ K, (μ.map KeySwitch.switch) (some K) = KeySwitch.pivotProb ^ 169 * L K)
    (h : KeySwitch.KeyInstances → PMF Bool) (b : Bool) :
    ((μ.map KeySwitch.switch).bind fun o => h (o.getD K₀)) b =
      (μ.map KeySwitch.switch) none * h K₀ b + KeySwitch.pivotProb ^ 169 * (L.bind h) b := by
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_option, tsum_fintype]
  simp only [hμ, mul_assoc, Finset.mul_sum]
  rfl

/-- `|(a h + p x) - (a h + p y)| = p |x - y|`, in `ℝ≥0∞` read as reals. -/
theorem abs_toReal_affine (a h p x y : ℝ≥0∞) (ha : a ≠ ⊤) (hh : h ≠ ⊤) (hp : p ≠ ⊤) (hx : x ≠ ⊤)
    (hy : y ≠ ⊤) :
    |(a * h + p * x).toReal - (a * h + p * y).toReal| = p.toReal * |x.toReal - y.toReal| := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha hh) (ENNReal.mul_ne_top hp hx),
    ENNReal.toReal_add (ENNReal.mul_ne_top ha hh) (ENNReal.mul_ne_top hp hy),
    add_sub_add_left_eq_sub, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]

/-- **The probability that all 169 pivots are invertible**, `pivotProb ^ 169`. -/
noncomputable def pivotSucc : ℝ≥0 := (KeySwitch.pivotProb ^ 169).toNNReal

theorem coe_pivotSucc : (pivotSucc : ℝ) = (KeySwitch.pivotProb ^ 169).toReal := rfl

/-- **The advantage relation**: for every key-game distinguisher `D`, the switched distinguisher
has exactly `pivotSucc` times its advantage against the module-LWE game. The abort terms cancel:
both worlds abort with the same probability and then hand `D` the same `K₀`. -/
theorem mlweGame_adv_switchDist (keyS : ProbComp batch169.KeyCoins)
    (hk : keyS.eval = batch169.keyLaw)
    (D : QEnvironmentOn (Sender.KeyGame batch169 keyS).L (Sender.KeyGame batch169 keyS).spec)
    (κ : ℕ) (z : List Bool) :
    MLWEGame.adv (switchDist D) κ z = pivotSucc * (Sender.KeyGame batch169 keyS).adv D κ z := by
  have hL : (MLWEGame.left κ).run ((switchDist D) κ z) ((switchDist D).init κ z) =
      (KeySwitch.realChallenge.map KeySwitch.switch).bind fun o =>
        keyRun κ (D κ z) (D.init κ z) (o.getD K₀) := by
    refine (mlweWorld_run_liftReply mlweRealS κ (D κ z) (D.init κ z)).trans ?_
    rw [mlweRealS_eval, PMF.bind_map]
    simp only [swK_eq]
    rfl
  have hR : (MLWEGame.right κ).run ((switchDist D) κ z) ((switchDist D).init κ z) =
      (KeySwitch.uniformChallenge.map KeySwitch.switch).bind fun o =>
        keyRun κ (D κ z) (D.init κ z) (o.getD K₀) := by
    refine (mlweWorld_run_liftReply _ κ (D κ z) (D.init κ z)).trans ?_
    rw [mlweUniformS_eval, PMF.bind_map]
    simp only [swK_eq]
    rfl
  have kL : ((Sender.KeyGame batch169 keyS).left κ).run (D κ z) (D.init κ z) =
      KeySwitch.realKeys.bind (keyRun κ (D κ z) (D.init κ z)) := by
    refine (keyWorld_run_eq_bind _ κ (D κ z) (D.init κ z)).trans ?_
    rw [keyReal169_eval keyS hk]
    rfl
  have kR : ((Sender.KeyGame batch169 keyS).right κ).run (D κ z) (D.init κ z) =
      KeySwitch.uniformKeys.bind (keyRun κ (D κ z) (D.init κ z)) := by
    refine (keyWorld_run_eq_bind _ κ (D κ z) (D.init κ z)).trans ?_
    rw [keyUniform169_eval]
    rfl
  apply NNReal.eq
  simp only [QGame.adv, QWorld.dist, NNReal.coe_mul, Game.coe_advantage, Game.coe_succProbability]
  rw [hL, hR, kL, kR, switch_bind_apply _ _ KeySwitch.switch_real,
    switch_bind_apply _ _ KeySwitch.switch_uniform, KeySwitch.switch_none_eq.1, coe_pivotSucc]
  exact abs_toReal_affine _ _ _ _ _ (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    (ENNReal.pow_ne_top KeySwitch.pivotProb_ne_top) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- A uniform pivot is invertible with probability at most `1`. -/
theorem pivotProb_le_one : KeySwitch.pivotProb ≤ 1 := by
  rw [KeySwitch.pivotProb]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast Finset.card_le_univ _

theorem pivotSucc_le_one : pivotSucc ≤ 1 := by
  rw [pivotSucc, ← ENNReal.toNNReal_one]
  exact ENNReal.toNNReal_mono ENNReal.one_ne_top (pow_le_one₀ zero_le pivotProb_le_one)

theorem pivotSucc_ne_zero : pivotSucc ≠ 0 := by
  rw [pivotSucc, Ne, ENNReal.toNNReal_eq_zero_iff, not_or]
  exact ⟨pow_ne_zero _ KeySwitch.pivotProb_ne_zero, ENNReal.pow_ne_top KeySwitch.pivotProb_ne_top⟩

/-- **The key-game advantage is the module-LWE advantage divided by `pivotSucc`** (the paper's
`α⁻¹⁶⁹ η₈₄₅`). -/
theorem keyGame_adv_eq_div (keyS : ProbComp batch169.KeyCoins) (hk : keyS.eval = batch169.keyLaw)
    (D : QEnvironmentOn (Sender.KeyGame batch169 keyS).L (Sender.KeyGame batch169 keyS).spec)
    (κ : ℕ) (z : List Bool) :
    (Sender.KeyGame batch169 keyS).adv D κ z = MLWEGame.adv (switchDist D) κ z / pivotSucc := by
  rw [eq_div_iff pivotSucc_ne_zero, mlweGame_adv_switchDist keyS hk, mul_comm]

/-- **The additive form**: the key-game advantage is at most the module-LWE advantage plus the
pivot failure probability `1 - pivotSucc`. -/
theorem keyGame_adv_le (keyS : ProbComp batch169.KeyCoins) (hk : keyS.eval = batch169.keyLaw)
    (D : QEnvironmentOn (Sender.KeyGame batch169 keyS).L (Sender.KeyGame batch169 keyS).spec)
    (κ : ℕ) (z : List Bool) :
    (Sender.KeyGame batch169 keyS).adv D κ z ≤
      MLWEGame.adv (switchDist D) κ z + (1 - pivotSucc) := by
  rw [mlweGame_adv_switchDist keyS hk]
  have h1 : (Sender.KeyGame batch169 keyS).adv D κ z ≤ 1 := Game.advantage_le_one _ _
  calc (Sender.KeyGame batch169 keyS).adv D κ z =
        pivotSucc * (Sender.KeyGame batch169 keyS).adv D κ z +
          (1 - pivotSucc) * (Sender.KeyGame batch169 keyS).adv D κ z := by
        rw [← add_mul, add_tsub_cancel_of_le pivotSucc_le_one, one_mul]
    _ ≤ pivotSucc * (Sender.KeyGame batch169 keyS).adv D κ z + (1 - pivotSucc) * 1 :=
        add_le_add le_rfl (by gcongr)
    _ = _ := by rw [mul_one]

/-! ### The headline up to single-challenge module-LWE -/

/-- **The batch OT at `batch169` realizes `fbatchOT` up to single-challenge Module-LWE**, with no
hypotheses.

The single game is `MLWEGame` (rank 2, 845 samples, one uniform secret, `CBD₁` errors), the
reduction is `switchRed (redC …)`: the headline's reduction with its key-game replies passed through
the key switch. The simulators and the overheads are those of `batchOT_realizes_batch169_le`. The
error is `ε169 pA pZ κ + (1 - pivotSucc)`: the factor `1 / pivotSucc` of `keyGame_adv_eq_div`
cannot multiply the game term of `QEmulatesUpTo`, so it is paid additively (`keyGame_adv_le`),
with `1 - pivotSucc ≤ 2⁻⁴⁰⁸⁵` (`one_sub_pivotSucc_le`). -/
theorem batchOT_realizes_batch169_mlwe :
    QRealizesUpTo (batchOT batch169 encS169 keyS169)
      ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty))
      (simPoly (simConst batch169 1 1)) (fun pA pZ κ => ε169 pA pZ κ + (1 - pivotSucc))
      (fun _ : Fin 1 => MLWEGame)
      (fun A => idealAdvC A
        (simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))
      (fun A _ => switchRed (redC keyS169 A (fun _ =>
        redSel batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169)))
      (redPoly (redConst batch169 1 1)) := by
  intro AdvQ AdvR LAdv _ A pA hA
  obtain ⟨pS, hS, hSg, hR, hadv⟩ := batchOT_realizes_batch169_le AdvQ AdvR LAdv A pA hA
  refine ⟨pS, hS, hSg, fun j κ C => switchMachine_isBounded (hR j κ C),
    fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans ?_⟩
  simp only [Fin.sum_univ_one, adv_linkWith_switchRed]
  calc ε169 pA pZ κ + (Sender.KeyGame batch169 keyS169).adv
          (Z.linkWith (redC keyS169 A fun _ => redSel batch169 encS169 keyS169
            CorruptSender.Batch169.cfg169 Receiver.Hiding169.rowHiding169) C) κ z ≤
        ε169 pA pZ κ + (MLWEGame.adv (switchDist (Z.linkWith (redC keyS169 A fun _ =>
            redSel batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
              Receiver.Hiding169.rowHiding169) C)) κ z + (1 - pivotSucc)) :=
        add_le_add le_rfl (keyGame_adv_le keyS169 keyS169_eval _ κ z)
    _ = _ := by ring

/-- **The pointwise corollary with the multiplicative factor**: for every adversary and
environment within their budgets and every set of corrupted parties `C`, the advantage is at most
`ε169 pA pZ κ` plus the module-LWE advantage of the switched reduction divided by `pivotSucc`, as in
the paper (`α⁻¹⁶⁹ η₈₄₅`), with no additive pivot loss. -/
theorem batchOT_batch169_mlwe_le_div (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type)
    [∀ κ q, Finite (LAdv κ q)] (A : RealAdv batch169 AdvQ AdvR LAdv) (pA : Polynomial ℕ)
    (hA : A.PolyBounded pA) (C : Finset (Fin 2))
    (Z : QEnvironment 2 (BatchInput batch169) (OTOutput batch169.Output) AdvQ AdvR
      (fun _ => LP batch169) LAdv) (pZ : Polynomial ℕ) (hZ : Z.PolyBounded pZ) (κ : ℕ)
    (z : List Bool) :
    qAdvantage (batchOT batch169 encS169 keyS169)
        ((fbatchOT batch169).toQ (LP := fun _ => LP batch169) (LB := fun _ _ => Empty)).toQProtocol
        A (idealAdvC A (simAll batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169)) C Z κ z ≤
      ε169 pA pZ κ + MLWEGame.adv (Z.linkWith (switchRed (redC keyS169 A (fun _ =>
        redSel batch169 encS169 keyS169 CorruptSender.Batch169.cfg169
          Receiver.Hiding169.rowHiding169))) C) κ z / pivotSucc := by
  obtain ⟨-, -, -, -, hadv⟩ := batchOT_realizes_batch169_le AdvQ AdvR LAdv A pA hA
  refine (hadv C Z pZ hZ κ z).trans (le_of_eq ?_)
  rw [Fin.sum_univ_one, adv_linkWith_switchRed, keyGame_adv_eq_div keyS169 keyS169_eval]

/-! ### The numbers -/

/-- **One pivot is invertible with probability `α = ((1 - Q⁻¹)(1 - Q⁻²))²`**, `Q = 65437²⁵⁶`
(`KeySwitch.pivot_fraction`; the paper's `α`). -/
theorem pivotProb_toReal :
    KeySwitch.pivotProb.toReal =
      ((1 - 1 / (65437 : ℝ) ^ 256) * (1 - 1 / ((65437 : ℝ) ^ 256) ^ 2)) ^ 2 := by
  rw [KeySwitch.pivot_fraction.2.2, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have h1 : 1 ≤ (Ring512.q ^ 256) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have h2 : Ring512.q ^ 256 ≤ (Ring512.q ^ 256) ^ 2 := Nat.le_self_pow (by norm_num) _
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  have hQ : (65437 : ℝ) ^ 256 ≠ 0 := by positivity
  field_simp

/-- **All 169 pivots are invertible with probability `α¹⁶⁹`.** -/
theorem pivotSucc_toReal :
    (pivotSucc : ℝ) =
      (((1 - 1 / (65437 : ℝ) ^ 256) * (1 - 1 / ((65437 : ℝ) ^ 256) ^ 2)) ^ 2) ^ 169 := by
  rw [coe_pivotSucc, ENNReal.toReal_pow, pivotProb_toReal]

/-- Bernoulli: `1 - bⁿ ≤ n (1 - b)` for `b ≥ 0`. -/
theorem one_sub_pow_le (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : 1 - b ^ n ≤ n * (1 - b) := by
  have h := one_add_mul_le_pow (a := b - 1) (by linarith) n
  rw [add_sub_cancel] at h
  linarith

/-- `1 - (((1 - x)(1 - x²))²)¹⁶⁹ ≤ 676 x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_alpha_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (((1 - x) * (1 - x ^ 2)) ^ 2) ^ 169 ≤ 676 * x := by
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hβ0 : 0 ≤ (1 - x) * (1 - x ^ 2) := mul_nonneg (by linarith) (by linarith)
  have hβ1 : (1 - x) * (1 - x ^ 2) ≤ 1 := by nlinarith
  have h1β : 1 - (1 - x) * (1 - x ^ 2) ≤ 2 * x := by nlinarith [pow_nonneg hx0 3]
  have hα1 : 1 - ((1 - x) * (1 - x ^ 2)) ^ 2 ≤ 4 * x := by nlinarith
  have h := one_sub_pow_le (((1 - x) * (1 - x ^ 2)) ^ 2) (sq_nonneg _) 169
  calc 1 - (((1 - x) * (1 - x ^ 2)) ^ 2) ^ 169 ≤
        ((169 : ℕ) : ℝ) * (1 - ((1 - x) * (1 - x ^ 2)) ^ 2) := h
    _ ≤ ((169 : ℕ) : ℝ) * (4 * x) := mul_le_mul_of_nonneg_left hα1 (Nat.cast_nonneg _)
    _ = 676 * x := by push_cast; ring

/-- `2⁴⁰⁹⁵ ≤ 65437²⁵⁶`, by Bernoulli: `65437 = 2¹⁶ (1 - 99/2¹⁶)`. -/
theorem two_pow_le_Q : (2 : ℝ) ^ 4095 ≤ (65437 : ℝ) ^ 256 := by
  have hb := one_add_mul_le_pow (a := -(99 / 65536 : ℝ)) (by norm_num) 256
  have h2 : (1 : ℝ) / 2 ≤ (1 + -(99 / 65536 : ℝ)) ^ 256 := le_trans (by norm_num) hb
  have h1 : (65437 : ℝ) = 2 ^ 16 * (1 + -(99 / 65536)) := by norm_num
  have h3 : ((2 : ℝ) ^ 16) ^ 256 = 2 ^ 4095 * 2 :=
    (pow_mul (2 : ℝ) 16 256).symm.trans (pow_succ (2 : ℝ) 4095)
  rw [h1, mul_pow, h3]
  calc (2 : ℝ) ^ 4095 = 2 ^ 4095 * 2 * (1 / 2) := by
        rw [mul_assoc, mul_one_div_cancel two_ne_zero, mul_one]
    _ ≤ 2 ^ 4095 * 2 * (1 + -(99 / 65536 : ℝ)) ^ 256 := by gcongr

/-- `1 ≤ aⁿ` for `1 ≤ a`, with `a` and `n` explicit. -/
theorem one_le_pow_of (a : ℝ) (n : ℕ) (ha : 1 ≤ a) : 1 ≤ a ^ n := one_le_pow₀ ha

/-- The bound of `one_sub_pivotSucc_le` for any `Q ≥ 1`. -/
theorem one_sub_alpha_pow_le_div (Q : ℝ) (hQ : 1 ≤ Q) :
    1 - (((1 - 1 / Q) * (1 - 1 / Q ^ 2)) ^ 2) ^ 169 ≤ 676 / Q := by
  have hQ0 : 0 < Q := by linarith
  rw [← _root_.one_div_pow, div_eq_mul_one_div (676 : ℝ) Q]
  exact one_sub_alpha_pow_le _ (by positivity) ((div_le_one hQ0).mpr hQ)

/-- `676 / Q ≤ 2⁻⁴⁰⁸⁵` for `2⁴⁰⁹⁵ ≤ Q`. -/
theorem div_le_two_zpow (Q : ℝ) (hQ : (2 : ℝ) ^ 4095 ≤ Q) : 676 / Q ≤ 2 ^ (-4085 : ℤ) := by
  have e2 : (2 : ℝ) ^ (-4085 : ℤ) = (2 ^ 10) / 2 ^ 4095 := by
    rw [_root_.zpow_neg, zpow_ofNat, show 4095 = 10 + 4085 from rfl, pow_add,
      div_mul_cancel_left₀ (by positivity)]
  rw [e2]
  exact div_le_div₀ (by positivity) (by norm_num) (by positivity) hQ

/-- **The pivot failure probability**: `1 - pivotSucc ≤ 676 / 65437²⁵⁶ ≤ 2⁻⁴⁰⁸⁵`. -/
theorem one_sub_pivotSucc_le :
    ((1 - pivotSucc : ℝ≥0) : ℝ) ≤ 676 / (65437 : ℝ) ^ 256 ∧
      676 / (65437 : ℝ) ^ 256 ≤ 2 ^ (-4085 : ℤ) := by
  refine ⟨?_, div_le_two_zpow _ two_pow_le_Q⟩
  rw [NNReal.coe_sub pivotSucc_le_one, NNReal.coe_one, pivotSucc_toReal]
  exact one_sub_alpha_pow_le_div _ (one_le_pow_of 65437 256 (by norm_num))

end QromOT.BatchOTq.Final
