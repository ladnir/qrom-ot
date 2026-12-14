module

public import QromOT.Concrete.Ring512
public import CslibFrontier.Probability.PMF.Map
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Tactic.IrreducibleDef

/-!
# The key switch: 169 key instances from one module-LWE challenge

The protocol's lattice assumption concerns 169 independent key instances `(Aᵢ, Pᵢ)`, with
`Aᵢ ∈ R^{3×2}` uniform and either `Pᵢ = Aᵢ sᵢ + eᵢ` (short `sᵢ, eᵢ` with `CBD₁` coefficients) or
`Pᵢ ∈ R³` uniform. This file reduces it to one module-LWE challenge with a single uniform secret
`S ∈ R²` and `845 = 169 · 5` samples. A block of five samples is `(C, D, v, w)`, and the block
map sends it to `A = -D C⁻¹`, `P = w + A v`.

* (K1) `block_real`: in the real case `P = A e_v + e_w`; the shared secret cancels.
* (K2) `block_matrix_uniform`: `D ↦ -D C⁻¹` is a bijection, so `A` is uniform.
* (K3) `block_random_uniform`: `w ↦ w + A v` is a bijection, so `P` is uniform.
* (K4) `block_law_real`, `block_law_random`: the output laws of one block.
* (K5) `blocks_law_real`, `blocks_law_random`: 169 blocks sharing one secret, conditioned on
  invertible pivots, give independent outputs with the laws of (K4).
* (K6) `pivot_fraction`: `|GL₂(R)| = ((Q² - 1)(Q² - Q))²` with `Q = q²⁵⁶`.
* (K7) `cbd`, `cbdR`: the centred binomial law `CBD₁` on `ℤ_q` and on `R`.

The summary theorems `switch_real`, `switch_uniform`, `switch_none_eq` give the law of the whole
transformation `switch` under the two challenge games: conditioned on `switch` succeeding, the
output is `realKeys`, resp. `uniformKeys`, and the failure probability is the same in both games.

Distributions are `PMF`s; uniform draws are `Cslib.Probability.PMF.uniformOfFintype` and
independent tuples are `Cslib.Probability.PMF.pi`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.KeySwitch

open Polynomial Cslib Cslib.Probability.PMF Ring512 Matrix
open scoped ENNReal

/-! ### Types -/

/-- The ring `ℤ_q[X] / (X⁵¹² + 1)`. -/
abbrev R := Ring512.R

/-- A pivot `C ∈ R^{2×2}`. -/
abbrev M22 := Matrix (Fin 2) (Fin 2) R

/-- A public matrix `A, D ∈ R^{3×2}`. -/
abbrev M32 := Matrix (Fin 3) (Fin 2) R

/-- A vector in `R²`. -/
abbrev V2 := Fin 2 → R

/-- A vector in `R³`. -/
abbrev V3 := Fin 3 → R

/-- One five-sample block `(C, D, v, w)` of the module-LWE challenge. -/
abbrev Block := M22 × M32 × V2 × V3

/-- One key instance `(A, P)`. -/
abbrev Key := M32 × V3

/-- The 169 key instances of the protocol's assumption. -/
abbrev KeyInstances := Fin 169 → Key

/-- The 845-sample module-LWE challenge, as 169 five-sample blocks. -/
abbrev Challenge845 := Fin 169 → Block

open scoped Classical

instance : Nonempty {C : M22 // IsUnit C.det} := ⟨⟨1, by simp⟩⟩

/-- The pivot test `IsUnit C.det`, sealed so that the kernel never unfolds Mathlib's finite
search decision procedure for `IsUnit` over the `q ^ 2048` matrices; it is decided classically
inside `if`. -/
irreducible_def pivotOK (C : M22) : Prop := IsUnit C.det

theorem pivotOK_iff {C : M22} : pivotOK C ↔ IsUnit C.det := by rw [pivotOK_def]

theorem bind_congr' {α β : Type} (p : PMF α) {f g : α → PMF β} (h : ∀ a, f a = g a) :
    p.bind f = p.bind g := congrArg _ (funext h)

theorem map_congr' {α β : Type} (p : PMF α) {f g : α → β} (h : ∀ a, f a = g a) :
    p.map f = p.map g := congrArg (fun f => p.map f) (funext h)

theorem map_fun_const {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-! ### (K7) The centred binomial law -/

/-- The difference of two bits, in `ℤ_q`. -/
def bitDiff (b : Bool × Bool) : ZMod q := (if b.1 then 1 else 0) - (if b.2 then 1 else 0)

/-- (K7) `CBD₁` on `ℤ_q`: the difference of two independent fair bits. -/
def cbd : PMF (ZMod q) := (uniformOfFintype (Bool × Bool)).map bitDiff

theorem cbd_apply (x : ZMod q) :
    cbd x = (if x = 0 then 4⁻¹ else 0) + (if x = 1 then 4⁻¹ else 0) +
      (if x = -1 then 4⁻¹ else 0) + (if x = 0 then 4⁻¹ else 0) := by
  simp only [cbd, PMF.map_apply, uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, bitDiff]
  norm_num
  ring

theorem inv_four_add_inv_four : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- `CBD₁` gives `0` probability `1/2`. -/
theorem cbd_zero : cbd 0 = 2⁻¹ := by
  rw [cbd_apply]
  simp only [ite_true, show (0 : ZMod q) ≠ 1 by decide, show (0 : ZMod q) ≠ -1 by decide,
    ite_false, add_zero]
  exact inv_four_add_inv_four

/-- `CBD₁` gives `1` probability `1/4`. -/
theorem cbd_one : cbd 1 = 4⁻¹ := by
  rw [cbd_apply]
  simp [show (1 : ZMod q) ≠ 0 by decide, show (1 : ZMod q) ≠ -1 by decide]

/-- `CBD₁` gives `-1` probability `1/4`. -/
theorem cbd_neg_one : cbd (-1) = 4⁻¹ := by
  rw [cbd_apply]
  simp [show (-1 : ZMod q) ≠ 0 by decide, show (-1 : ZMod q) ≠ 1 by decide]

/-- `CBD₁` is supported on `{-1, 0, 1}`. -/
theorem cbd_eq_zero {x : ZMod q} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ -1) : cbd x = 0 := by
  rw [cbd_apply]
  simp [h0, h1, h2]

/-- (K7) `CBD₁` on `R`: independent `CBD₁` coefficients. -/
def cbdR : PMF R := (Cslib.Probability.PMF.pi fun _ : Fin 512 => cbd).map Negacyclic.ofCoeffs

/-- The coefficient vector of a `cbdR` sample has independent `CBD₁` coordinates. -/
theorem cbdR_map_coeffs :
    cbdR.map Negacyclic.coeffs = Cslib.Probability.PMF.pi fun _ : Fin 512 => cbd := by
  rw [cbdR, PMF.map_comp]
  exact PMF.map_id _

/-- Independent `CBD₁` elements of `R`, one per coordinate. -/
def cbdVec (k : ℕ) : PMF (Fin k → R) := Cslib.Probability.PMF.pi fun _ => cbdR

/-! ### The key laws -/

/-- A real key `(A, A s + e)` with `A` uniform and `s, e` from `CBD₁`. -/
def keyReal : PMF Key :=
  (uniformOfFintype M32).bind fun A => (cbdVec 2).bind fun s =>
    (cbdVec 3).map fun e => (A, A *ᵥ s + e)

/-- 169 independent real keys. -/
def realKeys : PMF KeyInstances := Cslib.Probability.PMF.pi fun _ => keyReal

/-- 169 uniform key instances. -/
def uniformKeys : PMF KeyInstances := uniformOfFintype KeyInstances

theorem uniformKeys_eq_pi :
    uniformKeys = Cslib.Probability.PMF.pi fun _ : Fin 169 => uniformOfFintype Key :=
  (pi_uniformOfFintype).symm

/-! ### (K1)–(K3) The block map -/

/-- The block map `(C, D, v, w) ↦ (A, P) = (-D C⁻¹, w + A v)`. -/
def blockMap (C : M22) (D : M32) (v : V2) (w : V3) : Key :=
  (-D * C⁻¹, w + (-D * C⁻¹) *ᵥ v)

/-- The block map on a block. -/
def blockMapB (b : Block) : Key := blockMap b.1 b.2.1 b.2.2.1 b.2.2.2

/-- (K1) In a real block the shared secret cancels: `w + A v = A e_v + e_w`. -/
theorem block_real {C : M22} (hC : IsUnit C.det) {D : M32} {S ev v : V2} {ew w : V3}
    (hv : v = C *ᵥ S + ev) (hw : w = D *ᵥ S + ew) :
    w + (-D * C⁻¹) *ᵥ v = (-D * C⁻¹) *ᵥ ev + ew := by
  subst hv hw
  have h : (-D * C⁻¹) *ᵥ (C *ᵥ S) = -(D *ᵥ S) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.mul_one, neg_mulVec]
  rw [mulVec_add, h]
  abel

/-- `D ↦ -D C⁻¹` as an equivalence, for invertible `C`. -/
def negMulInv {C : M22} (hC : IsUnit C.det) : M32 ≃ M32 where
  toFun D := -D * C⁻¹
  invFun A := -A * C
  left_inv D := by
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.mul_one]
  right_inv A := by
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.mul_one]

/-- (K2) For invertible `C`, `D ↦ -D C⁻¹` is a bijection and maps uniform `D` to uniform `A`. -/
theorem block_matrix_uniform {C : M22} (hC : IsUnit C.det) :
    Function.Bijective (fun D : M32 => -D * C⁻¹) ∧
      (uniformOfFintype M32).map (fun D : M32 => -D * C⁻¹) = uniformOfFintype M32 :=
  ⟨(negMulInv hC).bijective, uniformOfFintype_map_equiv (negMulInv hC)⟩

/-- (K3) For fixed `A` and `v`, `w ↦ w + A v` is a bijection and maps uniform `w` to uniform `P`;
jointly with a fixed `A`, the pair `(A, P)` has `P` uniform whatever `A` is. -/
theorem block_random_uniform (A : M32) (v : V2) :
    Function.Bijective (fun w : V3 => w + A *ᵥ v) ∧
      (uniformOfFintype V3).map (fun w => w + A *ᵥ v) = uniformOfFintype V3 ∧
      (uniformOfFintype V3).map (fun w => (A, w + A *ᵥ v)) =
        (uniformOfFintype V3).map fun P => (A, P) := by
  have h := uniformOfFintype_map_equiv (Equiv.addRight (A *ᵥ v) : V3 ≃ V3)
  refine ⟨(Equiv.addRight (A *ᵥ v)).bijective, h, ?_⟩
  conv_rhs => rw [← h, PMF.map_comp]
  exact map_congr' _ fun _ => rfl

/-! ### (K4) One block -/

/-- A real block with pivot `C` and secret `S`: `D` uniform, `e_v, e_w` from `CBD₁`. -/
def realSample (C : M22) (S : V2) : PMF Block :=
  (uniformOfFintype M32).bind fun D => (cbdVec 2).bind fun ev =>
    (cbdVec 3).map fun ew => (C, D, C *ᵥ S + ev, D *ᵥ S + ew)

/-- A random block with pivot `C`: `D, v, w` uniform. -/
def randomSample (C : M22) : PMF Block :=
  (uniformOfFintype M32).bind fun D => (uniformOfFintype V2).bind fun v =>
    (uniformOfFintype V3).map fun w => (C, D, v, w)

theorem realSample_map_congr {β : Type} (C : M22) (S : V2) {f g : Block → β}
    (h : ∀ D ev ew, f (C, D, C *ᵥ S + ev, D *ᵥ S + ew) = g (C, D, C *ᵥ S + ev, D *ᵥ S + ew)) :
    (realSample C S).map f = (realSample C S).map g := by
  simp only [realSample, PMF.map_bind, PMF.map_comp]
  exact bind_congr' _ fun D => bind_congr' _ fun ev => map_congr' _ fun ew => h D ev ew

theorem randomSample_map_congr {β : Type} (C : M22) {f g : Block → β}
    (h : ∀ D v w, f (C, D, v, w) = g (C, D, v, w)) :
    (randomSample C).map f = (randomSample C).map g := by
  simp only [randomSample, PMF.map_bind, PMF.map_comp]
  exact bind_congr' _ fun D => bind_congr' _ fun v => map_congr' _ fun w => h D v w

/-- (K4, real) For invertible `C`, the block map sends a real block to a real key, whatever the
shared secret `S`. -/
theorem block_law_real {C : M22} (hC : IsUnit C.det) (S : V2) :
    (realSample C S).map blockMapB = keyReal := by
  have h1 : (realSample C S).map blockMapB = (uniformOfFintype M32).bind fun D =>
      (cbdVec 2).bind fun ev => (cbdVec 3).map fun ew =>
        (negMulInv hC D, negMulInv hC D *ᵥ ev + ew) := by
    simp only [realSample, PMF.map_bind, PMF.map_comp]
    exact bind_congr' _ fun D => bind_congr' _ fun ev => map_congr' _ fun ew =>
      Prod.ext rfl (block_real hC (S := S) (ev := ev) (ew := ew) rfl rfl)
  rw [h1, keyReal]
  exact uniformOfFintype_bind_bijective (negMulInv hC).bijective fun _ => rfl

/-- (K4, real) The same with `C` uniform among invertible pivots. -/
theorem block_law_real_unit (S : V2) :
    (uniformOfFintype {C : M22 // IsUnit C.det}).bind
      (fun C => (realSample C.1 S).map blockMapB) = keyReal := by
  simp only [fun C : {C : M22 // IsUnit C.det} => block_law_real C.2 S]
  exact PMF.bind_const _ _

/-- (K4, random) For invertible `C`, the block map sends a random block to a uniform key. -/
theorem block_law_random {C : M22} (hC : IsUnit C.det) :
    (randomSample C).map blockMapB = uniformOfFintype Key := by
  have h1 : (randomSample C).map blockMapB = (uniformOfFintype M32).bind fun D =>
      (uniformOfFintype V3).map fun P => (negMulInv hC D, P) := by
    simp only [randomSample, PMF.map_bind, PMF.map_comp]
    refine bind_congr' _ fun D => ?_
    have : ∀ v : V2, (uniformOfFintype V3).map (blockMapB ∘ fun w => (C, D, v, w)) =
        (uniformOfFintype V3).map fun P => (negMulInv hC D, P) := fun v =>
      (map_congr' _ fun _ => rfl).trans (block_random_uniform (-D * C⁻¹) v).2.2
    rw [bind_congr' _ this]
    exact PMF.bind_const _ _
  rw [h1, ← uniformOfFintype_prod]
  exact uniformOfFintype_bind_bijective (negMulInv hC).bijective fun _ => rfl

/-- (K4, random) The same with `C` uniform among invertible pivots. -/
theorem block_law_random_unit :
    (uniformOfFintype {C : M22 // IsUnit C.det}).bind
      (fun C => (randomSample C.1).map blockMapB) = uniformOfFintype Key := by
  simp only [fun C : {C : M22 // IsUnit C.det} => block_law_random C.2]
  exact PMF.bind_const _ _

/-! ### The two challenge games and the switch -/

/-- A real block for secret `S`: `C, D` uniform, `v = C S + e_v`, `w = D S + e_w`. -/
def blockSampleReal (S : V2) : PMF Block := (uniformOfFintype M22).bind fun C => realSample C S

/-- The real challenge: one uniform shared secret `S ∈ R²` and 169 independent real blocks. -/
def realChallenge : PMF Challenge845 :=
  (uniformOfFintype V2).bind fun S => Cslib.Probability.PMF.pi fun _ => blockSampleReal S

/-- The random challenge: all 845 samples and answers uniform. -/
def uniformChallenge : PMF Challenge845 := uniformOfFintype Challenge845

/-- A uniform block is a uniform pivot followed by a random block. -/
theorem uniform_block_eq :
    uniformOfFintype Block = (uniformOfFintype M22).bind fun C => randomSample C := by
  rw [← uniformOfFintype_prod M22 (M32 × V2 × V3), ← uniformOfFintype_prod M32 (V2 × V3),
    ← uniformOfFintype_prod V2 V3]
  simp only [randomSample, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem uniformChallenge_eq_pi :
    uniformChallenge = Cslib.Probability.PMF.pi fun _ : Fin 169 => uniformOfFintype Block :=
  (pi_uniformOfFintype).symm

/-- The block map on one block, `none` if the pivot is singular. -/
def blockOut (b : Block) : Option Key := if pivotOK b.1 then some (blockMapB b) else none

/-- All components of an option tuple, if every one is present. -/
def seqOpt {n : ℕ} {β : Type} (x : Fin n → Option β) : Option (Fin n → β) :=
  if h : ∀ i, (x i).isSome then some fun i => (x i).get (h i) else none

/-- The key switch: the block map on each block, `none` if some pivot is singular. -/
def switch (ch : Challenge845) : Option KeyInstances := seqOpt fun i => blockOut (ch i)

theorem seqOpt_eq_some_iff {n : ℕ} {β : Type} (x : Fin n → Option β) (K : Fin n → β) :
    seqOpt x = some K ↔ x = fun i => some (K i) := by
  unfold seqOpt
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      rfl
  · simp only [false_iff]
    rintro rfl
    exact h fun i => rfl

theorem seqOpt_isNone {n : ℕ} {β : Type} (x : Fin n → Option β) :
    (seqOpt x).isNone = !decide (∀ i, (x i).isSome = true) := by
  unfold seqOpt
  split_ifs with h <;> simp [h]

/-- `switch` succeeds exactly when every pivot is invertible, and then outputs the block maps. -/
theorem switch_eq_some_iff (ch : Challenge845) (K : KeyInstances) :
    switch ch = some K ↔ ∀ i, IsUnit (ch i).1.det ∧ blockMapB (ch i) = K i := by
  rw [switch, seqOpt_eq_some_iff, funext_iff]
  refine forall_congr' fun i => ?_
  unfold blockOut
  split_ifs with h <;> simp_all [pivotOK_iff]

/-- `switch` fails exactly when some pivot is singular. -/
theorem switch_eq_none_iff (ch : Challenge845) :
    switch ch = none ↔ ∃ i, ¬ IsUnit (ch i).1.det := by
  rw [← Option.isNone_iff_eq_none, switch, seqOpt_isNone]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
  refine exists_congr fun i => ?_
  unfold blockOut
  split_ifs with h <;> simp_all [pivotOK_iff]

/-! ### Laws of option tuples -/

/-- The number of invertible pivots. -/
def pivotCount : ℕ := (Finset.univ.filter fun C : M22 => pivotOK C).card

/-- The probability that a uniform pivot is invertible. -/
def pivotProb : ℝ≥0∞ := (pivotCount : ℝ≥0∞) / Fintype.card M22

theorem pivotProb_ne_zero : pivotProb ≠ 0 := by
  rw [pivotProb, Ne, ENNReal.div_eq_zero_iff, not_or]
  refine ⟨?_, ENNReal.natCast_ne_top _⟩
  have : pivotCount ≠ 0 := Finset.card_ne_zero.2 ⟨1, by simp [pivotOK_iff]⟩
  exact_mod_cast this

theorem pivotProb_ne_top : pivotProb ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast Fintype.card_ne_zero)

/-- A uniform pivot; if it is invertible a draw from `L`, otherwise `none`. -/
def optLaw (L : PMF Key) : PMF (Option Key) :=
  (uniformOfFintype M22).bind fun C => if pivotOK C then L.map some else PMF.pure none

theorem optLaw_some (L : PMF Key) (k : Key) : optLaw L (some k) = pivotProb * L k := by
  have hs : ∀ C : M22, (if pivotOK C then L.map some else PMF.pure none) (some k) =
      if pivotOK C then L k else 0 := fun C => by
    split_ifs
    · exact map_apply_of_injective L (Option.some_injective _) k
    · simp [PMF.pure_apply]
  simp only [optLaw, PMF.bind_apply, uniformOfFintype_apply, tsum_fintype, hs]
  rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pivotProb,
    pivotCount, div_eq_mul_inv]
  ring

theorem optLaw_map_isSome (L : PMF Key) :
    (optLaw L).map Option.isSome =
      (uniformOfFintype M22).map fun C => decide (pivotOK C) := by
  rw [optLaw, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure_comp]
  refine bind_congr' _ fun C => ?_
  by_cases h : pivotOK C
  · rw [ite_eq_left h, PMF.map_comp, Function.comp_apply, decide_eq_true h]
    exact map_fun_const L true
  · rw [ite_eq_right h, PMF.pure_map, Function.comp_apply, decide_eq_false h]
    rfl

/-- The law of a tuple of options gathered by `seqOpt`. -/
def switchLaw (L : PMF Key) : PMF (Option KeyInstances) :=
  (Cslib.Probability.PMF.pi fun _ : Fin 169 => optLaw L).map seqOpt

theorem map_seqOpt_some {n : ℕ} {β : Type} [Finite β] (P : Fin n → PMF (Option β))
    (K : Fin n → β) :
    ((Cslib.Probability.PMF.pi P).map seqOpt) (some K) = ∏ i, P i (some (K i)) := by
  rw [PMF.map_apply, tsum_eq_single (fun i => some (K i))]
  · rw [ite_eq_left ((seqOpt_eq_some_iff _ _).2 rfl).symm, pi_apply]
  · intro x hx
    rw [ite_eq_right]
    intro h
    exact hx ((seqOpt_eq_some_iff _ _).1 h.symm)

theorem option_isNone_map {β : Type} (p : PMF (Option β)) : (p.map Option.isNone) true = p none := by
  rw [PMF.map_apply, tsum_eq_single none]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some _ => simp

theorem map_seqOpt_none {n : ℕ} {β : Type} [Finite β] (P : Fin n → PMF (Option β)) :
    ((Cslib.Probability.PMF.pi P).map seqOpt) none =
      ((Cslib.Probability.PMF.pi fun i => (P i).map Option.isSome).map
        fun b => !decide (∀ i, b i = true)) true := by
  have h := pi_map P (fun _ => Option.isSome)
  rw [← option_isNone_map, PMF.map_comp, h, PMF.map_comp]
  exact congrArg (fun f => (PMF.map f (Cslib.Probability.PMF.pi P)) true)
    (funext fun x => by simp only [Function.comp_apply, seqOpt_isNone])

/-- (K5 core) The value of `switchLaw L` at `some K`. -/
theorem switchLaw_some (L : PMF Key) (K : KeyInstances) :
    switchLaw L (some K) = pivotProb ^ 169 * Cslib.Probability.PMF.pi (fun _ => L) K := by
  rw [switchLaw, map_seqOpt_some, pi_apply]
  simp only [optLaw_some, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The failure probability of `switchLaw L` does not depend on `L`. -/
theorem switchLaw_none (L L' : PMF Key) : switchLaw L none = switchLaw L' none := by
  rw [switchLaw, switchLaw, map_seqOpt_none, map_seqOpt_none]
  simp only [optLaw_map_isSome]

/-- The failure probability of `switchLaw L` is `1 - pivotProb ^ 169`. -/
theorem switchLaw_none_eq (L : PMF Key) : switchLaw L none = 1 - pivotProb ^ 169 := by
  have htot : ∑ o, switchLaw L o = 1 := by
    simpa only [tsum_fintype] using (switchLaw L).tsum_coe
  have hpi : ∑ K, Cslib.Probability.PMF.pi (fun _ : Fin 169 => L) K = 1 := by
    simpa only [tsum_fintype] using (Cslib.Probability.PMF.pi fun _ : Fin 169 => L).tsum_coe
  rw [Fintype.sum_option] at htot
  simp only [switchLaw_some, ← Finset.mul_sum, hpi, mul_one] at htot
  refine ENNReal.eq_sub_of_add_eq ?_ htot
  exact ENNReal.pow_ne_top pivotProb_ne_top

/-! ### (K5) 169 blocks sharing one secret -/

theorem blockSampleReal_map_blockOut (S : V2) :
    (blockSampleReal S).map blockOut = optLaw keyReal := by
  rw [blockSampleReal, PMF.map_bind, optLaw]
  refine bind_congr' _ fun C => ?_
  by_cases hC : pivotOK C
  · rw [ite_eq_left hC, ← block_law_real (pivotOK_iff.1 hC) S, PMF.map_comp]
    exact realSample_map_congr C S fun D ev ew => by simp only [blockOut, ite_eq_left hC]; rfl
  · rw [ite_eq_right hC, realSample_map_congr C S (g := fun _ => none) fun D ev ew => by
      simp only [blockOut, ite_eq_right hC]]
    exact map_fun_const _ _

theorem uniformBlock_map_blockOut :
    (uniformOfFintype Block).map blockOut = optLaw (uniformOfFintype Key) := by
  rw [uniform_block_eq, PMF.map_bind, optLaw]
  refine bind_congr' _ fun C => ?_
  by_cases hC : pivotOK C
  · rw [ite_eq_left hC, ← block_law_random (pivotOK_iff.1 hC), PMF.map_comp]
    exact randomSample_map_congr C fun D v w => by simp only [blockOut, ite_eq_left hC]; rfl
  · rw [ite_eq_right hC, randomSample_map_congr C (g := fun _ => none) fun D v w => by
      simp only [blockOut, ite_eq_right hC]]
    exact map_fun_const _ _

theorem pi_map_switch (P : Fin 169 → PMF Block) :
    (Cslib.Probability.PMF.pi P).map switch =
      (Cslib.Probability.PMF.pi fun i => (P i).map blockOut).map seqOpt := by
  rw [pi_map, PMF.map_comp]
  exact map_congr' _ fun _ => by rw [Function.comp_apply]; rfl

/-- (K5, real) For any shared secret `S`, the switch of 169 real blocks is `switchLaw keyReal`:
it fails with probability `1 - pivotProb ^ 169`, and otherwise outputs 169 independent real keys,
`P[switch = some K] = pivotProb ^ 169 · ∏ᵢ keyReal (K i)`. -/
theorem blocks_law_real (S : V2) :
    (Cslib.Probability.PMF.pi fun _ : Fin 169 => blockSampleReal S).map switch =
      switchLaw keyReal := by
  rw [pi_map_switch]
  simp only [blockSampleReal_map_blockOut]
  rw [switchLaw]

/-- (K5, random) The switch of 169 uniform blocks is `switchLaw (uniformOfFintype Key)`. -/
theorem blocks_law_random :
    uniformChallenge.map switch = switchLaw (uniformOfFintype Key) := by
  rw [uniformChallenge_eq_pi, pi_map_switch]
  simp only [uniformBlock_map_blockOut]
  rw [switchLaw]

/-- The real challenge's switch law does not depend on how the shared secret was drawn. -/
theorem realChallenge_map_switch : realChallenge.map switch = switchLaw keyReal := by
  rw [realChallenge, PMF.map_bind]
  simp only [blocks_law_real]
  exact PMF.bind_const _ _

/-- The switch of the real challenge, conditioned on success, is `realKeys`. -/
theorem switch_real (K : KeyInstances) :
    (realChallenge.map switch) (some K) = pivotProb ^ 169 * realKeys K := by
  rw [realChallenge_map_switch, switchLaw_some, realKeys]

/-- The switch of the random challenge, conditioned on success, is `uniformKeys`. -/
theorem switch_uniform (K : KeyInstances) :
    (uniformChallenge.map switch) (some K) = pivotProb ^ 169 * uniformKeys K := by
  rw [blocks_law_random, switchLaw_some, uniformKeys_eq_pi]

/-- The switch fails with the same probability `1 - pivotProb ^ 169` in both games. -/
theorem switch_none_eq :
    (realChallenge.map switch) none = (uniformChallenge.map switch) none ∧
      (realChallenge.map switch) none = 1 - pivotProb ^ 169 := by
  rw [realChallenge_map_switch, blocks_law_random]
  exact ⟨switchLaw_none _ _, switchLaw_none_eq _⟩

/-! ### (K6) The fraction of invertible pivots -/

section Pivot

instance fact_irreducible_pos : Fact (Irreducible (X ^ 256 - Polynomial.C c : (ZMod q)[X])) :=
  ⟨irreducible_X_pow_sub_C c_sq⟩

instance fact_irreducible_neg :
    Fact (Irreducible (X ^ 256 - Polynomial.C (-c) : (ZMod q)[X])) :=
  ⟨irreducible_X_pow_sub_C neg_c_sq⟩

/-- The power basis of `ℤ_q[X] / (X²⁵⁶ - s)`. -/
def pbK (s : ZMod q) : PowerBasis (ZMod q) (K s) :=
  AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (by norm_num) s)

instance fintypeK (s : ZMod q) : Fintype (K s) := Module.fintypeOfFintype (pbK s).basis

theorem card_K (s : ZMod q) : Fintype.card (K s) = q ^ 256 := by
  rw [Module.card_fintype (pbK s).basis, ZMod.card, Fintype.card_fin, pbK,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

theorem natCard_matrix22 (X : Type) [Finite X] :
    Nat.card (Matrix (Fin 2) (Fin 2) X) = Nat.card X ^ 4 := by
  rw [Nat.card_congr (Matrix.of (m := Fin 2) (n := Fin 2) (α := X)).symm, Nat.card_fun,
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin, ← pow_mul]

theorem natCard_R : Nat.card R = q ^ 512 := by
  rw [Nat.card_eq_fintype_card, card_R]

theorem natCard_K (s : ZMod q) : Nat.card (K s) = q ^ 256 := by
  rw [Nat.card_eq_fintype_card, card_K]

/-- `R^{2×2}` has `q ^ 2048` elements. -/
theorem card_M22 : Fintype.card M22 = q ^ 2048 := by
  rw [← Nat.card_eq_fintype_card, natCard_matrix22, natCard_R, ← pow_mul,
    show 512 * 4 = 2048 from rfl]

/-- The componentwise images of a pivot in the two quotient fields. -/
def pivotSplit (C : M22) :
    Matrix (Fin 2) (Fin 2) (K c) × Matrix (Fin 2) (Fin 2) (K (-c)) :=
  (C.map (psi c_sq), C.map (psi neg_c_sq))

theorem pivotSplit_injective : Function.Injective pivotSplit := by
  intro C C' h
  simp only [pivotSplit, Prod.mk.injEq] at h
  refine Matrix.ext fun i j => ?_
  have h1 := congrFun (congrFun h.1 i) j
  have h2 := congrFun (congrFun h.2 i) j
  simp only [Matrix.map_apply] at h1 h2
  refine sub_eq_zero.1 (eq_zero_of_psi (C i j - C' i j) ?_ ?_)
  · rw [map_sub, h1, sub_self]
  · rw [map_sub, h2, sub_self]

theorem pivotSplit_bijective : Function.Bijective pivotSplit := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨pivotSplit_injective, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
    natCard_matrix22 R, natCard_matrix22 (K c), natCard_matrix22 (K (-c)), natCard_R,
    natCard_K, natCard_K, ← mul_pow, ← pow_add, show 256 + 256 = 512 from rfl]

theorem isUnit_iff_psi (x : R) :
    IsUnit x ↔ IsUnit (psi c_sq x) ∧ IsUnit (psi neg_c_sq x) := by
  refine ⟨fun h => ⟨h.map _, h.map _⟩, fun h => ?_⟩
  exact isUnit_of_psi_ne_zero x h.1.ne_zero h.2.ne_zero

theorem pivotOK_iff_split (C : M22) :
    pivotOK C ↔ IsUnit (pivotSplit C).1.det ∧ IsUnit (pivotSplit C).2.det := by
  rw [pivotOK_iff, isUnit_iff_psi, RingHom.map_det, RingHom.map_det]
  rfl

/-- `GL₂(F)` as the invertible matrices. -/
def glEquiv (F : Type) [Field F] :
    GL (Fin 2) F ≃ {M : Matrix (Fin 2) (Fin 2) F // IsUnit M.det} where
  toFun u := ⟨u.1, (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit⟩
  invFun M := ((Matrix.isUnit_iff_isUnit_det _).2 M.2).unit
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

theorem card_unit_det (F : Type) [Field F] [Fintype F] :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) F => IsUnit M.det).card =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr (glEquiv F),
    Matrix.card_GL_field, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]

/-- (K6) The number of invertible pivots is `|GL₂(F_Q)|² = ((Q² - 1)(Q² - Q))²` with
`Q = q²⁵⁶`, out of `q ^ 2048` matrices; `pivotOK C` is `IsUnit C.det` (`pivotOK_iff`). -/
theorem pivot_fraction :
    pivotCount = (((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256)) ^ 2 ∧
      Fintype.card M22 = q ^ 2048 ∧
      pivotProb = (((((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256)) ^ 2 : ℕ) : ℝ≥0∞) /
        (q ^ 2048 : ℕ) := by
  have hcount : pivotCount = ((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256) *
      (((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256)) := by
    let e := Equiv.ofBijective _ pivotSplit_bijective
    have himage : (Finset.univ.filter fun C : M22 => pivotOK C).map e.toEmbedding =
        (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (K c) => IsUnit M.det) ×ˢ
          (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (K (-c)) => IsUnit M.det) := by
      ext ⟨M, N⟩
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, pivotOK_iff_split]
      rw [show pivotSplit (e.symm (M, N)) = (M, N) from e.apply_symm_apply (M, N)]
    rw [pivotCount, ← Finset.card_map e.toEmbedding, himage, Finset.card_product, card_unit_det,
      card_unit_det, card_K, card_K]
  have hQ : ((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256) *
      (((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256)) =
      (((q ^ 256) ^ 2 - 1) * ((q ^ 256) ^ 2 - q ^ 256)) ^ 2 := (sq _).symm
  refine ⟨hcount.trans hQ, card_M22, ?_⟩
  rw [pivotProb, hcount, hQ, card_M22]

end Pivot

end QromOT.BatchOT.KeySwitch
