module

public import EchoOT.NativeSenderIdealTiming

/-!
# Moving the two hidden writes across a measured interval

During the interval the controllers use one measured schedule fixed
independently of both private addresses. The continuation can depend on both
addresses, all measured history, and the common current table.
-/

public section

namespace EchoOT.NativeSenderIdealTiming

open Cslib.Quantum Finset ProofInterface
open scoped BigOperators NNReal

variable {K Q V Z M Out : Type} {width : ℕ}
  [Fintype K] [Fintype Q] [Fintype Z] [Nonempty K] [Fintype M] [Fintype Out]
variable (pre : Prefix K Q V Z M width) (H : Tables K Q V)
variable (G : K × K → Tables K Q V)
variable (same : ∀ (a : K × K) x, x ≠ .inl a.1 → x ≠ .inl a.2 →
  (G a).encode pre.mr pre.proof x = H.encode pre.mr pre.proof x)

include same in
omit [Nonempty K] in
private theorem uniform_pair_energy (φ : Workspace K Q Z width) :
    (∑ a : K × K, ‖Hybrid.queryGate ((G a).encode pre.mr pre.proof) φ -
      Hybrid.queryGate (H.encode pre.mr pre.proof) φ‖ ^ 2) ≤
        (2 * Real.sqrt (2 * (Fintype.card K : ℝ))) ^ 2 * ‖φ‖ ^ 2 := by
  let weight (k : K) := QueryAmplitude.mass (Hybrid.amplitudes φ) (.inl k)
  let d : ℝ := Fintype.card K
  have restricted : (∑ k : K, weight k) ≤ ‖φ‖ ^ 2 := by
    rw [← Hybrid.total_mass, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => QueryAmplitude.mass_nonneg (Hybrid.amplitudes φ) (.inr q))
  have fstSum : (∑ a : K × K, weight a.1) = d * ∑ k, weight k := by
    rw [Fintype.sum_prod_type, mul_sum]
    simp [d, nsmul_eq_mul]
  have sndSum : (∑ a : K × K, weight a.2) = d * ∑ k, weight k := by
    simp [Fintype.sum_prod_type, d, nsmul_eq_mul]
  calc
    _ ≤ ∑ a : K × K, 4 * (weight a.1 + weight a.2) := by
      refine sum_le_sum fun a _ => ?_
      have h := HiddenPair.pair_gate_gap (H.encode pre.mr pre.proof)
        ((G a).encode pre.mr pre.proof) (.inl a.1) (.inl a.2) (same a) φ
      rw [dist_eq_norm] at h
      have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
        Real.sq_sqrt (add_nonneg (QueryAmplitude.mass_nonneg _ _) (QueryAmplitude.mass_nonneg _ _))] using sq
    _ = 4 * (d * ∑ k, weight k) + 4 * (d * ∑ k, weight k) := by
      rw [← mul_sum, sum_add_distrib, fstSum, sndSum, mul_add]
    _ ≤ 4 * (d * ‖φ‖ ^ 2) + 4 * (d * ‖φ‖ ^ 2) := by
      gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [d]; ring

include same in
/-- Independent uniformly sampled MR19 labels can be programmed at the start
or at the end of this measured interval. The score keeps the original
registers. The bound concerns coherent queries while the labels are hidden. -/
theorem measured_delay_bound
    (post : K × K → M → Workspace K Q Z width →ₗᵢ[ℂ] EuclideanSpace ℂ Out)
    (event : K × K → M → Finset Out) :
    |(𝔼 a : K, 𝔼 t : K, ∑ m, measureProb (post (a,t) m (pre.branch (G (a,t)) m)) (event (a,t) m)) -
      (𝔼 a : K, 𝔼 t : K, ∑ m, measureProb (post (a,t) m (pre.branch H m)) (event (a,t) m))| ≤
      2 * (MeasuredQueries.queries pre.schedule : ℝ) * Real.sqrt (2 / Fintype.card K) := by
  let J := (K × K) × M
  let wa (_ : J) : ℝ≥0 := (Fintype.card K : ℝ≥0)⁻¹ ^ 2
  let v (src : K × K → Tables K Q V) (j : J) := pre.branch (src j.1) j.2
  let after (j : J) := post j.1 j.2
  let test (j : J) := event j.1 j.2
  have weights (f : J → ℝ) :
      (∑ j, (wa j : ℝ) * f j) = 𝔼 a : K, 𝔼 t : K, ∑ m, f ((a,t),m) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [wa, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
      Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, mul_assoc, pow_two]
  have unit (src : K × K → Tables K Q V) : (∑ j, (wa j : ℝ) * ‖v src j‖ ^ 2) = 1 := by
    rw [weights]
    simp only [v, Prefix.branch_total, Fintype.expect_const]
  have diff := RefreshDistance.abs_weighted_post_sub_le wa (v G) (v (fun _ => H)) after test
    (unit G) (unit (fun _ => H))
  rw [weights, weights] at diff
  refine diff.trans ?_
  let d : ℝ := Fintype.card K
  have pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let count : ℝ := MeasuredQueries.queries pre.schedule
  have all : (∑ j : J, ‖v G j - v (fun _ => H) j‖ ^ 2) ≤ (2 * √(2 * d) * count) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact MeasuredQueries.sensitivity_of_query_energy pre.schedule (H.encode pre.mr pre.proof)
      (fun pair => (G pair).encode pre.mr pre.proof) (2 * √(2 * d)) (by positivity)
      (uniform_pair_energy pre H G same) pre.state pre.normalized
  have energy : (∑ j : J, (wa j : ℝ) * ‖v G j - v (fun _ => H) j‖ ^ 2) ≤
      (2 * count * √(2 / d)) ^ 2 := by
    simp only [wa, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sum]
    calc
      _ ≤ d⁻¹ ^ 2 * (2 * √(2 * d) * count) ^ 2 := mul_le_mul_of_nonneg_left all (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
  exact Real.sqrt_le_iff.mpr ⟨by positivity, energy⟩

end EchoOT.NativeSenderIdealTiming
