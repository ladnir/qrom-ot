/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the cslib-frontier LICENSE.
The direct-sum triangle argument is adapted from cslib-frontier's
Computability/QueryComplexity/Quantum/MeasuredPrefix.lean at 7493145990d39616feecda2d58c8ba34483bb83d.
-/

module

public import EchoOT.Interaction
public import EchoOT.Hybrid

/-!
# Coherent queries interleaved with classical communication

An activation reads the complete classical history and emits a measured command. A query slot
also prepares live query registers and queries the table before the emission. The next activation
receives the command and the previous history. For a fixed table-independent server tape its
replies and private state are functions of that history.
-/

public section

namespace EchoOT.MeasuredQueries

open Hybrid Finset

abbrev Basis (A : Type) (w : ℕ) (Z : Type) := (A × BitVec w) × Z

inductive Schedule (A : Type) (w : ℕ) (Z : Type) [Fintype A] [Fintype Z] :
    (T : Type) → [Fintype T] → Type 1
  | start : Schedule A w Z Unit
  | localStep {T Q} [history : Fintype T] [outcomes : Fintype Q] (prior : Schedule A w Z T)
      (emit : Interaction.Activation Q T (Basis A w Z)) : Schedule A w Z (T × Q)
  | slot {T Q} [history : Fintype T] [outcomes : Fintype Q] (prior : Schedule A w Z T)
      (prepare : T → Registers A w Z →ₗᵢ[ℂ] Registers A w Z)
      (emit : Interaction.Activation Q T (Basis A w Z)) : Schedule A w Z (T × Q)

variable {A Z : Type} {w : ℕ} [Fintype A] [Fintype Z]

@[expose] def queries {T} [Fintype T] : Schedule A w Z T → ℕ
  | .start => 0
  | .localStep (history := _) (outcomes := _) p _ => queries p
  | .slot (history := _) (outcomes := _) p _ _ => queries p + 1

@[expose] noncomputable def branch {T} [Fintype T] (H : A → BitVec w) (ψ : Registers A w Z) :
    Schedule A w Z T → T → Registers A w Z
  | .start, () => ψ
  | .localStep (history := _) (outcomes := _) p emit, (t, q) =>
    ClassicalPort.residual q (emit t (branch H ψ p t))
  | .slot (history := _) (outcomes := _) p prepare emit, (t, q) =>
    ClassicalPort.residual q (emit t (queryGate H (prepare t (branch H ψ p t))))

theorem branch_total {T} [Fintype T] (p : Schedule A w Z T) (H : A → BitVec w)
    (ψ : Registers A w Z) : ∑ t, ‖branch H ψ p t‖ ^ 2 = ‖ψ‖ ^ 2 := by
  induction p with
  | start => simp [branch]
  | localStep p emit ih =>
    simp only [Fintype.sum_prod_type, branch]
    convert ih using 1
    exact sum_congr rfl fun t _ => by
      simpa only [ClassicalPort.emit, LinearIsometry.norm_map] using
        ClassicalPort.sum_weight (emit t (branch H ψ p t))
  | slot p prepare emit ih =>
    simp only [Fintype.sum_prod_type, branch]
    convert ih using 1
    exact sum_congr rfl fun t _ => by
      simpa only [ClassicalPort.emit, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map] using
        ClassicalPort.sum_weight (emit t (queryGate H (prepare t (branch H ψ p t))))

private noncomputable def branchLinear (H : A → BitVec w) {T : Type} [Fintype T] :
    Schedule A w Z T → T → Registers A w Z →ₗ[ℂ] Registers A w Z
  | .start, () => LinearMap.id
  | .localStep (history := _) (outcomes := _) p emit, (t,q) =>
    (ClassicalPort.residual q).comp ((emit t).toLinearMap.comp (branchLinear H p t))
  | .slot (history := _) (outcomes := _) p prepare emit, (t,q) =>
    (ClassicalPort.residual q).comp ((emit t).toLinearMap.comp
      ((queryGate H).toLinearEquiv.toLinearMap.comp ((prepare t).toLinearMap.comp (branchLinear H p t))))

private theorem branchLinear_apply {T : Type} [Fintype T] (p : Schedule A w Z T)
    (H : A → BitVec w) (ψ : Registers A w Z) (t : T) : branchLinear H p t ψ = branch H ψ p t := by
  induction p with
  | start => cases t; rfl
  | localStep p emit ih => obtain ⟨t,q⟩ := t; simp [branchLinear, branch, ih]
  | slot p prepare emit ih => obtain ⟨t,q⟩ := t; simp [branchLinear, branch, ih]

/-- Retain the measured history in a transcript register. The final
readout still has exactly the probabilities of the branch interpreter. -/
noncomputable def readout {T : Type} [Fintype T] (p : Schedule A w Z T) (H : A → BitVec w) :
    Registers A w Z →ₗᵢ[ℂ] EuclideanSpace ℂ (T × Basis A w Z) where
  toFun ψ := WithLp.toLp 2 fun tz => branchLinear H p tz.1 ψ tz.2
  map_add' _ _ := by ext ⟨t,z⟩; simp
  map_smul' _ _ := by ext ⟨t,z⟩; simp
  norm_map' ψ := by
    let u : EuclideanSpace ℂ (T × Basis A w Z) := WithLp.toLp 2 fun tz => branchLinear H p tz.1 ψ tz.2
    change ‖u‖ = ‖ψ‖
    have slice (t : T) : ClassicalPort.residual t u = branch H ψ p t := by
      change branchLinear H p t ψ = _
      exact branchLinear_apply p H ψ t
    have sum := ClassicalPort.sum_weight u
    simp only [ClassicalPort.emit, slice, branch_total] at sum
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sum.symm

theorem readout_residual {T : Type} [Fintype T] (p : Schedule A w Z T) (H : A → BitVec w)
    (ψ : Registers A w Z) (t : T) : ClassicalPort.residual t (readout p H ψ) = branch H ψ p t := by
  change branchLinear H p t ψ = _
  exact branchLinear_apply p H ψ t

open scoped Classical in
theorem readout_event {T : Type} [Fintype T] (p : Schedule A w Z T) (H : A → BitVec w)
    (ψ : Registers A w Z) (event : T → Finset (Basis A w Z)) :
    Cslib.Quantum.measureProb (readout p H ψ) (Finset.univ.filter (fun tz => tz.2 ∈ event tz.1)) =
      ∑ t, Cslib.Quantum.measureProb (branch H ψ p t) (event t) := by
  classical
  have coord (t : T) (z : Basis A w Z) : readout p H ψ (t,z) = branch H ψ p t z := by
    exact congrArg (fun v : Registers A w Z => v z) (readout_residual p H ψ t)
  simp only [Cslib.Quantum.measureProb, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [coord]
  rw [← sum_filter]
  simp

private theorem triangle {J E : Type} [Fintype J] [NormedAddCommGroup E]
    (u v s : J → E) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (huv : ∑ j, ‖u j - v j‖ ^ 2 ≤ d ^ 2) (hvs : ∑ j, ‖v j - s j‖ ^ 2 ≤ e ^ 2) :
    ∑ j, ‖u j - s j‖ ^ 2 ≤ (d + e) ^ 2 := by
  let pack (f : J → E) : PiLp 2 (fun _ : J => E) := WithLp.toLp 2 f
  have sq (f g : J → E) : ‖pack f - pack g‖ ^ 2 = ∑ j, ‖f j - g j‖ ^ 2 := by
    simp [pack, PiLp.norm_sq_eq_of_L2]
  rw [← sq] at huv hvs ⊢
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ((sq_le_sq₀ (norm_nonneg _) hd).mp huv)
        ((sq_le_sq₀ (norm_nonneg _) he).mp hvs))) 2

private theorem emit_distance {Q W : Type} [Fintype Q] [Fintype W]
    (emit : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (Q × W))
    (u v : EuclideanSpace ℂ W) :
    ∑ q, ‖ClassicalPort.residual q (emit u) - ClassicalPort.residual q (emit v)‖ ^ 2 =
      ‖u - v‖ ^ 2 := by
  simpa only [ClassicalPort.emit, ← map_sub, LinearIsometry.norm_map] using
    ClassicalPort.sum_weight (emit (u - v))

private theorem query_distance (H : A → BitVec w) (G : A → A → BitVec w)
    (same : ∀ a x, x ≠ a → G a x = H x) (u : Registers A w Z) :
    ∑ a, ‖queryGate (G a) u - queryGate H u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
  calc
    _ ≤ ∑ a, 4 * QueryAmplitude.mass (amplitudes u) a := by
      refine sum_le_sum fun a _ => ?_
      have h := pow_le_pow_left₀ dist_nonneg (query_gate_gap (G a) H a (same a) u) 2
      simpa only [dist_eq_norm, mul_pow, Real.sq_sqrt (QueryAmplitude.mass_nonneg _ _),
        show (2 : ℝ) ^ 2 = 4 by norm_num] using h
    _ = _ := by rw [← mul_sum, total_mass]

/-- A query-energy bound over a family of changes lifts to all measured
branches. Later preparations and emissions can use the full transcript. -/
theorem sensitivity_of_query_energy {T I : Type} [Fintype T] [Fintype I] (p : Schedule A w Z T)
    (H : A → BitVec w) (G : I → A → BitVec w) (c : ℝ) (nonneg : 0 ≤ c)
    (energy : ∀ u : Registers A w Z, ∑ i, ‖queryGate (G i) u - queryGate H u‖ ^ 2 ≤ c ^ 2 * ‖u‖ ^ 2)
    (ψ : Registers A w Z) (unit : ‖ψ‖ = 1) :
    ∑ i, ∑ t, ‖branch (G i) ψ p t - branch H ψ p t‖ ^ 2 ≤ (c * (queries p : ℝ)) ^ 2 := by
  induction p with
  | start => simp [queries, branch]
  | localStep p emit ih =>
    simpa only [Fintype.sum_prod_type, branch, queries, emit_distance] using ih
  | @slot T Q _ _ p prepare emit ih =>
    let output (K L : A → BitVec w) (tq : T × Q) :=
      ClassicalPort.residual tq.2 (emit tq.1 (queryGate K (prepare tq.1 (branch L ψ p tq.1))))
    have h := triangle (J := I × (T × Q)) (fun (a, t) => output (G a) (G a) t)
      (fun (a, t) => output (G a) H t) (fun (_, t) => output H H t)
      (by positivity : 0 ≤ c * (queries p : ℝ)) nonneg
    simp only [output, Fintype.sum_prod_type, emit_distance] at h
    have propagated : ∑ a, ∑ t, ‖queryGate (G a) (prepare t (branch (G a) ψ p t)) -
        queryGate (G a) (prepare t (branch H ψ p t))‖ ^ 2 ≤ (c * (queries p : ℝ)) ^ 2 := by
      simpa only [← map_sub, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map] using ih
    have fresh : ∑ a, ∑ t, ‖queryGate (G a) (prepare t (branch H ψ p t)) -
        queryGate H (prepare t (branch H ψ p t))‖ ^ 2 ≤ c ^ 2 := by
      rw [sum_comm]
      calc
        _ ≤ ∑ t, c ^ 2 * ‖prepare t (branch H ψ p t)‖ ^ 2 :=
          sum_le_sum fun t _ => energy _
        _ = _ := by rw [← mul_sum]; norm_num [branch_total, unit]
    have result := h propagated fresh
    simpa only [branch, Fintype.sum_prod_type, emit_distance, queries, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one] using result

/-- Sensitivity to changing one entry. Every slot is counted even when its
preparation depends on previous measured emissions. -/
theorem sensitivity {T} [Fintype T] (p : Schedule A w Z T)
    (H : A → BitVec w) (G : A → A → BitVec w) (same : ∀ a x, x ≠ a → G a x = H x)
    (ψ : Registers A w Z) (unit : ‖ψ‖ = 1) :
    ∑ a, ∑ t, ‖branch (G a) ψ p t - branch H ψ p t‖ ^ 2 ≤ (2 * (queries p : ℝ)) ^ 2 := by
  apply sensitivity_of_query_energy p H G 2 (by norm_num) _ ψ unit
  intro u
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using query_distance H G same u

end EchoOT.MeasuredQueries
