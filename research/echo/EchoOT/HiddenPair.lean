module

public import EchoOT.Hybrid

/-!
# Reprogramming two hidden addresses in a session-local oracle

The reference table, input state and intervening operations are fixed before
sampling the hidden pair. The replacement values and final event may depend
on both addresses. For an address group, choose a uniform first address and
an independent uniform nonzero offset to sample without replacement.
-/

public section

namespace EchoOT.HiddenPair

open Cslib.Quantum EchoOT.Hybrid

variable {A Z : Type*} [Fintype A] [Fintype Z] {w : ℕ}

/-- The two rows are compared on the same input vector. -/
theorem pair_gate_gap (H G : A → BitVec w) (a b : A)
    (same : ∀ x, x ≠ a → x ≠ b → G x = H x) (ψ : Registers A w Z) :
    dist (queryGate G ψ) (queryGate H ψ) ≤
      2 * √(QueryAmplitude.mass (amplitudes ψ) a + QueryAmplitude.mass (amplitudes ψ) b) := by
  classical
  let s := amplitudes ψ
  let m := QueryAmplitude.mass s
  let row (x : A) := ∑ y, ∑ z, Complex.normSq
    (QueryAmplitude.applyQuery G s x y z - QueryAmplitude.applyQuery H s x y z)
  have bound (x : A) : row x ≤ (if x = a then 4 * m a else 0) +
      (if x = b then 4 * m b else 0) := by
    by_cases xa : x = a
    · subst x
      have hb : 0 ≤ (if a = b then 4 * m b else 0) :=
        by split <;> simp [m, QueryAmplitude.mass_nonneg]
      simpa [row, m] using
        (QueryAmplitude.row_bound G H s a).trans (le_add_of_nonneg_right hb)
    · by_cases xb : x = b
      · subst x
        simpa [row, m, xa] using QueryAmplitude.row_bound G H s b
      · simp [row, same x xa xb, xa, xb]
  have d2 : dist (queryGate G ψ) (queryGate H ψ) ^ 2 ≤ 4 * (m a + m b) := by
    rw [dist_sq_eq, amplitudes_queryGate, amplitudes_queryGate, QueryAmplitude.distanceSq_eq]
    change ∑ x, row x ≤ _
    calc
      _ ≤ ∑ x, ((if x = a then 4 * m a else 0) + (if x = b then 4 * m b else 0)) :=
        Finset.sum_le_sum (fun x _ => bound x)
      _ = _ := by simp [Finset.sum_add_distrib, mul_add]
  have h := add_nonneg (QueryAmplitude.mass_nonneg s a) (QueryAmplitude.mass_nonneg s b)
  apply (sq_le_sq₀ dist_nonneg (by positivity)).1
  change _ ≤ (2 * √(m a + m b)) ^ 2
  nlinarith only [d2, Real.sq_sqrt h]

private theorem sum_sqrt_pair (perm : Equiv.Perm A) (ψ : Registers A w Z) (unit : ‖ψ‖ = 1) :
    ∑ a, √(QueryAmplitude.mass (amplitudes ψ) a + QueryAmplitude.mass (amplitudes ψ) (perm a))
      ≤ √(Fintype.card A : ℝ) * √2 := by
  let m := QueryAmplitude.mass (amplitudes ψ)
  have total : ∑ a, m a = 1 := by rw [Hybrid.total_mass, unit, one_pow]
  have totalPair : ∑ a, (m a + m (perm a)) = 2 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp, total]
    norm_num
  have cauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset A)
    (f := fun _ => (1 : ℝ)) (g := fun a => m a + m (perm a)) (fun _ => zero_le_one)
    (fun a => add_nonneg (QueryAmplitude.mass_nonneg _ a) (QueryAmplitude.mass_nonneg _ (perm a)))
  simpa [totalPair, m] using cauchy

/-- Sample `a` uniformly and use `perm a` as the second address. The
modified table can depend on the pair. The proof uses a single reference
prefix for every sample of `a`. -/
theorem uniform_translated_pair_gap [Nonempty A] {Out : Type*} [Fintype Out] (perm : Equiv.Perm A)
    (H : A → BitVec w) (G : A → A → BitVec w)
    (same : ∀ a x, x ≠ a → x ≠ perm a → G a x = H x)
    (afterQuery : ℕ → Registers A w Z →ₗᵢ[ℂ] Registers A w Z) (ψ : Registers A w Z)
    (normalized : ‖ψ‖ = 1) (steps : ℕ)
    (post : A → Registers A w Z →ₗᵢ[ℂ] EuclideanSpace ℂ Out) (event : A → Finset Out) :
    let refRun := run (fun i => queryRound H (afterQuery i)) ψ
    let modRun := fun a => run (fun i => queryRound (G a) (afterQuery i)) ψ
    (∑ a, |measureProb (post a (modRun a steps)) (event a) - measureProb (post a (refRun steps)) (event a)|) /
      (Fintype.card A : ℝ) ≤ 2 * steps * √(2 / (Fintype.card A : ℝ)) := by
  let refRun := run (fun i => queryRound H (afterQuery i)) ψ
  let modRun := fun a => run (fun i => queryRound (G a) (afterQuery i)) ψ
  let gap := fun a => |measureProb (post a (modRun a steps)) (event a) - measureProb (post a (refRun steps)) (event a)|
  let d : ℝ := Fintype.card A
  let m (i : ℕ) (a : A) := QueryAmplitude.mass (amplitudes (refRun i)) a
  change (∑ a, gap a) / d ≤ 2 * steps * √(2 / d)
  have nrm (i : ℕ) : ‖refRun i‖ = 1 := by
    induction i with
    | zero => exact normalized
    | succ i ih => simpa only [refRun, run, LinearIsometry.norm_map] using ih
  have cost (a : A) : gap a ≤ ∑ i ∈ Finset.range steps, 2 * √(m i a + m i (perm a)) := by
    apply Hybrid.measure_after_prefix (fun i => queryRound (G a) (afterQuery i))
      (fun i => queryRound H (afterQuery i)) ψ normalized
    intro i _
    change dist (afterQuery i (queryGate (G a) (refRun i))) (afterQuery i (queryGate H (refRun i))) ≤ _
    rw [(afterQuery i).isometry.dist_eq]
    exact pair_gate_gap H (G a) a (perm a) (same a) (refRun i)
  have perStep (i : ℕ) : (∑ a, 2 * √(m i a + m i (perm a))) ≤ 2 * (√d * √2) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sqrt_pair perm (refRun i) (nrm i)) (by norm_num)
  have total : (∑ a, gap a) ≤ steps * (2 * (√d * √2)) := by
    calc
      _ ≤ ∑ a, ∑ i ∈ Finset.range steps, 2 * √(m i a + m i (perm a)) :=
        Finset.sum_le_sum (fun a _ => cost a)
      _ = ∑ i ∈ Finset.range steps, ∑ a, 2 * √(m i a + m i (perm a)) := Finset.sum_comm
      _ ≤ ∑ _i ∈ Finset.range steps, 2 * (√d * √2) := Finset.sum_le_sum (fun i _ => perStep i)
      _ = _ := by simp [nsmul_eq_mul]
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc]
  apply (div_le_div_iff₀ hd (Real.sqrt_pos.mpr hd)).2
  calc
    _ ≤ (steps * (2 * (√d * √2))) * √d := mul_le_mul_of_nonneg_right total (Real.sqrt_nonneg _)
    _ = (2 * steps * √2) * (√d)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hd.le]

/-- Sampling a first address and a nonzero offset uniformly gives the
uniform distribution on ordered pairs of distinct addresses. -/
def addressPairEquiv (A : Type*) [AddCommGroup A] :
    (A × {e : A // e ≠ 0}) ≃ {p : A × A // p.1 ≠ p.2} where
  toFun ae := ⟨(ae.1, ae.1 + ae.2.val), fun h =>
    ae.2.property (add_left_cancel (a := ae.1) (by simpa using h.symm))⟩
  invFun p := (p.1.1, ⟨p.1.2 - p.1.1, sub_ne_zero.mpr p.2.symm⟩)
  left_inv := by rintro ⟨a, e, he⟩; simp
  right_inv := by rintro ⟨⟨a, b⟩, hab⟩; simp

/-- Average over both independent draws. The modified oracle and the final
predicate may depend on the first address and the nonzero offset together. -/
theorem without_replacement_gap [AddCommGroup A] [Nontrivial A] [DecidableEq A] {Out : Type*} [Fintype Out]
    (H : A → BitVec w) (G : {e : A // e ≠ 0} → A → A → BitVec w)
    (same : ∀ e a x, x ≠ a → x ≠ a + e.val → G e a x = H x)
    (afterQuery : ℕ → Registers A w Z →ₗᵢ[ℂ] Registers A w Z) (ψ : Registers A w Z)
    (normalized : ‖ψ‖ = 1) (steps : ℕ)
    (post : {e : A // e ≠ 0} → A → Registers A w Z →ₗᵢ[ℂ] EuclideanSpace ℂ Out)
    (event : {e : A // e ≠ 0} → A → Finset Out) :
    let refRun := run (fun i => queryRound H (afterQuery i)) ψ
    let modRun := fun e a => run (fun i => queryRound (G e a) (afterQuery i)) ψ
    (∑ e, (∑ a, |measureProb (post e a (modRun e a steps)) (event e a) -
                   measureProb (post e a (refRun steps)) (event e a)|) / (Fintype.card A : ℝ)) /
      (Fintype.card {e : A // e ≠ 0} : ℝ) ≤ 2 * steps * √(2 / (Fintype.card A : ℝ)) := by
  let _ : Nonempty {e : A // e ≠ 0} := (exists_ne (0 : A)).elim (fun x hx => ⟨⟨x, hx⟩⟩)
  let bound := 2 * (steps : ℝ) * √(2 / (Fintype.card A : ℝ))
  dsimp only
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2
  calc
    _ ≤ ∑ _e : {e : A // e ≠ 0}, bound := Finset.sum_le_sum fun e _ =>
      uniform_translated_pair_gap (Equiv.addRight e.val) H (G e) (same e)
        afterQuery ψ normalized steps (post e) (event e)
    _ = _ := by simp [bound, nsmul_eq_mul, mul_comm]

end EchoOT.HiddenPair
