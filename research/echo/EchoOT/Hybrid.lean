module

public import CslibFrontier.Foundations.Quantum.Measurement.Overlap
public import EchoOT.QueryAmplitude

/-!
# Charging replacements on the reference execution

`run step x i` is the joint state immediately before activation `i`, with
initial state `x`. A local bound only needs to hold on the reference execution.
An activation may include the adversary, environment and their retained
registers. For a deferred-measurement implementation these registers can
include the classical transcript and the workspace that purifies it.
-/

public section

namespace EchoOT.Hybrid

variable {X : Type*}

@[expose] def run (step : ℕ → X → X) (initial : X) : ℕ → X
  | 0 => initial
  | i + 1 => step i (run step initial i)

variable [PseudoMetricSpace X]

/-- The comparison path uses the reference prefix, changes the current
activation, and propagates the resulting error through the actual suffix. -/
theorem dist_run_le_sum (actual reference : ℕ → X → X) (initial : X)
    (steps : ℕ) (cost : ℕ → ℝ)
    (contract : ∀ i < steps, ∀ x y, dist (actual i x) (actual i y) ≤ dist x y)
    (localBound : ∀ i < steps, let x := run reference initial i
      dist (actual i x) (reference i x) ≤ cost i) :
    dist (run actual initial steps) (run reference initial steps) ≤
      ∑ i ∈ Finset.range steps, cost i := by
  induction steps with
  | zero => simp [run]
  | succ n ih =>
    have prefixBound := ih (fun i hi => contract i (Nat.lt_succ_of_lt hi))
      (fun i hi => localBound i (Nat.lt_succ_of_lt hi))
    rw [run, run, Finset.sum_range_succ]
    exact (dist_triangle _ (actual n (run reference initial n)) _).trans
      (add_le_add ((contract n (Nat.lt_succ_self n) _ _).trans prefixBound)
        (localBound n (Nat.lt_succ_self n)))

/-- The same joint continuation follows each of the two possible oracle
gates. Its dependence on the current register contents is unrestricted
subject to contraction on the joint space. Only gate replacements are charged. -/
theorem interleaved_queries (actualQuery referenceQuery continuation : ℕ → X → X)
    (initial : X) (steps : ℕ) (cost : ℕ → ℝ)
    (queryContract : ∀ i < steps, ∀ x y, dist (actualQuery i x) (actualQuery i y) ≤ dist x y)
    (contContract : ∀ i < steps, ∀ x y, dist (continuation i x) (continuation i y) ≤ dist x y)
    (localBound : ∀ i < steps, let x := run (fun j => continuation j ∘ referenceQuery j) initial i
      dist (actualQuery i x) (referenceQuery i x) ≤ cost i) :
    dist (run (fun j => continuation j ∘ actualQuery j) initial steps)
      (run (fun j => continuation j ∘ referenceQuery j) initial steps) ≤
      ∑ i ∈ Finset.range steps, cost i := by
  apply dist_run_le_sum
  · exact fun i hi x y => (contContract i hi _ _).trans (queryContract i hi x y)
  · exact fun i hi => (contContract i hi _ _).trans (localBound i hi)

section Measurement

open Cslib.Quantum

variable {ι : Type*} [Fintype ι]

private theorem norm_run (step : ℕ → EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ : EuclideanSpace ℂ ι) (i : ℕ) :
    ‖run (fun j => step j) ψ i‖ = ‖ψ‖ := by
  induction i with
  | zero => rfl
  | succ i ih => simpa only [run, LinearIsometry.norm_map] using ih

/-- For joint pure-state isometries the sum bounds every terminal
computational-basis event, for every initial unit vector. In particular the
initial state need not factor over the oracle, adversary, and reference registers. -/
theorem measure_event_gap
    (actual reference : ℕ → EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ : EuclideanSpace ℂ ι) (normalized : ‖ψ‖ = 1)
    (steps : ℕ) (cost : ℕ → ℝ) (event : Finset ι)
    (localBound : ∀ i < steps, let x := run (fun j => reference j) ψ i
      dist (actual i x) (reference i x) ≤ cost i) :
    |measureProb (run (fun j => actual j) ψ steps) event -
     measureProb (run (fun j => reference j) ψ steps) event| ≤
      ∑ i ∈ Finset.range steps, cost i := by
  have stateBound := dist_run_le_sum (fun j => actual j) (fun j => reference j) ψ steps cost
    (fun i _ x y => ((actual i).isometry.dist_eq x y).le) localBound
  rw [dist_eq_norm] at stateBound
  exact (abs_measureProb_sub_le_norm_sub ((norm_run actual ψ steps).trans normalized)
    ((norm_run reference ψ steps).trans normalized) event).trans stateBound

/-- After the differing prefix, both executions can run the same quantum
continuation before the reference measures its output. The continuation
can use information revealed at the end of the prefix. -/
theorem measure_after_prefix {Out : Type*} [Fintype Out]
    (actual reference : ℕ → EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ : EuclideanSpace ℂ ι) (normalized : ‖ψ‖ = 1)
    (steps : ℕ) (cost : ℕ → ℝ) (post : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ Out)
    (event : Finset Out)
    (localBound : ∀ i < steps, let x := run (fun j => reference j) ψ i
      dist (actual i x) (reference i x) ≤ cost i) :
    |measureProb (post (run (fun j => actual j) ψ steps)) event -
     measureProb (post (run (fun j => reference j) ψ steps)) event| ≤
      ∑ i ∈ Finset.range steps, cost i := by
  have bound := dist_run_le_sum (fun j => actual j) (fun j => reference j) ψ steps cost
    (fun i _ x y => ((actual i).isometry.dist_eq x y).le) localBound
  apply (abs_measureProb_sub_le_norm_sub
    ((post.norm_map _).trans ((norm_run actual ψ steps).trans normalized))
    ((post.norm_map _).trans ((norm_run reference ψ steps).trans normalized)) event).trans
  rwa [← dist_eq_norm, post.isometry.dist_eq]

end Measurement

section Oracle

open Cslib.Quantum

variable {A Z : Type*} [Fintype A] [Fintype Z] {w : ℕ}

/-- The full workspace is part of the Hilbert space on which the XOR gate acts. -/
abbrev Registers (A : Type*) (w : ℕ) (Z : Type*) [Fintype A] [Fintype Z] :=
  EuclideanSpace ℂ ((A × BitVec w) × Z)

def amplitudes (ψ : Registers A w Z) : QueryAmplitude.State A w Z :=
  fun a y z => ψ ((a, y), z)

/-- Linear isometry obtained by permuting just the address and target labels. -/
noncomputable def queryGate (H : A → BitVec w) :
    Registers A w Z ≃ₗᵢ[ℂ] Registers A w Z :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((GlobalOracle.basisPermutation H).prodCongr (Equiv.refl Z))

theorem amplitudes_queryGate (H : A → BitVec w) (ψ : Registers A w Z) :
    amplitudes (queryGate H ψ) = QueryAmplitude.applyQuery H (amplitudes ψ) := by
  funext a y z
  rw [QueryAmplitude.applyQuery_at]
  rfl

theorem dist_sq_eq (ψ φ : Registers A w Z) :
    dist ψ φ ^ 2 = QueryAmplitude.distanceSq (amplitudes ψ) (amplitudes φ) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, QueryAmplitude.distanceSq_eq]
  simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq]
  rfl

theorem query_gate_gap (H G : A → BitVec w) (a : A) (same : ∀ x, x ≠ a → H x = G x)
    (ψ : Registers A w Z) :
    dist (queryGate H ψ) (queryGate G ψ) ≤ 2 * √(QueryAmplitude.mass (amplitudes ψ) a) := by
  have one := QueryAmplitude.one_query_reprogramming H G a same (amplitudes ψ)
  rw [← amplitudes_queryGate, ← amplitudes_queryGate, ← dist_sq_eq] at one
  have mass := QueryAmplitude.mass_nonneg (amplitudes ψ) a
  apply (sq_le_sq₀ dist_nonneg (by positivity)).1
  nlinarith only [one, Real.sq_sqrt mass]

/-- One query followed by the shared processing of the joint workspace. -/
@[expose] noncomputable def queryRound (H : A → BitVec w)
    (afterQuery : Registers A w Z →ₗᵢ[ℂ] Registers A w Z) :
    Registers A w Z →ₗᵢ[ℂ] Registers A w Z :=
  afterQuery.comp (queryGate H).toLinearIsometry

/-- Across finitely many queries, every terminal event has a probability gap
bounded by twice the sum of square roots of the reference pre-query masses.
The two oracle tables may differ at a different address on each query. -/
theorem reprogrammed_queries_event_gap (H G : ℕ → A → BitVec w) (point : ℕ → A)
    (afterQuery : ℕ → Registers A w Z →ₗᵢ[ℂ] Registers A w Z)
    (ψ : Registers A w Z) (normalized : ‖ψ‖ = 1) (steps : ℕ)
    (event : Finset ((A × BitVec w) × Z))
    (same : ∀ i < steps, ∀ x, x ≠ point i → H i x = G i x) :
    let hRun := fun j => queryRound (H j) (afterQuery j)
    let gRun := fun j => queryRound (G j) (afterQuery j)
    |measureProb (run (fun j => hRun j) ψ steps) event -
     measureProb (run (fun j => gRun j) ψ steps) event| ≤
      ∑ i ∈ Finset.range steps,
        2 * √(QueryAmplitude.mass (amplitudes (run (fun j => gRun j) ψ i)) (point i)) := by
  apply measure_event_gap _ _ ψ normalized
  intro i hi
  let x := run (fun j => queryRound (G j) (afterQuery j)) ψ i
  change dist (afterQuery i (queryGate (H i) x)) (afterQuery i (queryGate (G i) x)) ≤
    2 * √(QueryAmplitude.mass (amplitudes x) (point i))
  rw [(afterQuery i).isometry.dist_eq]
  exact query_gate_gap (H i) (G i) (point i) (same i hi) _

theorem total_mass (ψ : Registers A w Z) :
    ∑ x, QueryAmplitude.mass (amplitudes ψ) x = ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, QueryAmplitude.mass,
    Complex.normSq_eq_norm_sq]
  rfl

private theorem sum_sqrt_mass {N : Type*} [Fintype N] (address : N ↪ A)
    (ψ : Registers A w Z) (unit : ‖ψ‖ = 1) :
    (∑ n, √(QueryAmplitude.mass (amplitudes ψ) (address n))) ≤ √(Fintype.card N : ℝ) := by
  classical
  let m := QueryAmplitude.mass (amplitudes ψ)
  have nonneg (a : A) : 0 ≤ m a := QueryAmplitude.mass_nonneg _ _
  have total : ∑ a, m a = 1 := by rw [total_mass, unit, one_pow]
  have subsetMass : (∑ n, m (address n)) ≤ 1 := by
    calc
      _ = ∑ a ∈ Finset.univ.image address, m a :=
        (Finset.sum_image (fun _ _ _ _ h => address.injective h)).symm
      _ ≤ ∑ a, m a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => nonneg a)
      _ = 1 := total
  have cauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset N)
    (f := fun _ => (1 : ℝ)) (g := fun n => m (address n)) (fun _ => zero_le_one)
    (fun n => nonneg (address n))
  have sqrtMass : √(∑ n, m (address n)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt subsetMass
  simpa [m] using cauchy.trans
    (mul_le_mul_of_nonneg_left sqrtMass (Real.sqrt_nonneg _))

/-- One hidden uniform nonce selects the modified address for all `steps` calls.
The original table, initial state, and interleaved isometries are fixed before
that sample. Even the measured terminal event may depend on the sampled nonce. -/
theorem fresh_nonce_queries_event_gap {N : Type*} [Fintype N] [Nonempty N]
    (address : N ↪ A) (H : A → BitVec w) (G : N → A → BitVec w)
    (same : ∀ n x, x ≠ address n → G n x = H x)
    (afterQuery : ℕ → Registers A w Z →ₗᵢ[ℂ] Registers A w Z) (ψ : Registers A w Z)
    (normalized : ‖ψ‖ = 1) (steps : ℕ) (event : N → Finset ((A × BitVec w) × Z)) :
    let refRun := run (fun i => queryRound H (afterQuery i)) ψ
    let modRun := fun n => run (fun i => queryRound (G n) (afterQuery i)) ψ
    (∑ n, |measureProb (modRun n steps) (event n) - measureProb (refRun steps) (event n)|) /
      (Fintype.card N : ℝ) ≤ 2 * steps / √(Fintype.card N : ℝ) := by
  let refRun := run (fun i => queryRound H (afterQuery i)) ψ
  let modRun := fun n => run (fun i => queryRound (G n) (afterQuery i)) ψ
  let gap := fun n => |measureProb (modRun n steps) (event n) -
    measureProb (refRun steps) (event n)|
  let m := fun i n => QueryAmplitude.mass (amplitudes (refRun i)) (address n)
  let d : ℝ := Fintype.card N
  change (∑ n, gap n) / d ≤ 2 * steps / √d
  have cost (n : N) : gap n ≤ ∑ i ∈ Finset.range steps, 2 * √(m i n) :=
    reprogrammed_queries_event_gap (fun _ => G n) (fun _ => H) (fun _ => address n)
      afterQuery ψ normalized steps (event n) (fun _ _ => same n)
  have perStep (i : ℕ) : (∑ n, 2 * √(m i n)) ≤ 2 * √d := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sqrt_mass address (refRun i)
      ((norm_run (fun j => queryRound H (afterQuery j)) ψ i).trans normalized)) (by norm_num)
  have total : (∑ n, gap n) ≤ steps * (2 * √d) := by
    calc
      _ ≤ ∑ n, ∑ i ∈ Finset.range steps, 2 * √(m i n) := Finset.sum_le_sum fun n _ => cost n
      _ = ∑ i ∈ Finset.range steps, ∑ n, 2 * √(m i n) := Finset.sum_comm
      _ ≤ ∑ _i ∈ Finset.range steps, 2 * √d := Finset.sum_le_sum fun i _ => perStep i
      _ = _ := by simp [nsmul_eq_mul]
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_div_iff₀ hd (Real.sqrt_pos.mpr hd)).2
  calc
    _ ≤ (steps * (2 * √d)) * √d := mul_le_mul_of_nonneg_right total (Real.sqrt_nonneg _)
    _ = 2 * steps * (√d)^2 := by ring
    _ = 2 * steps * d := by rw [Real.sq_sqrt hd.le]

end Oracle
end EchoOT.Hybrid
