module

public import EchoOT.NativeSenderIdealDelay

/-! The timing charge includes both the early poll on collision and coherent
queries before handoff. Later behavior on the collision branch is arbitrary. -/
public section
namespace EchoOT.NativeSenderIdealTiming
open Cslib.Quantum Finset ProofInterface
open scoped BigOperators

variable {K Q V Z M Out : Type} {width : ℕ}
  [Fintype K] [Fintype Q] [Fintype Z] [Nonempty K] [Fintype M] [Fintype Out] [DecidableEq K]

noncomputable def collisionScore (f : K → ℝ) : ℝ :=
  𝔼 a : K, 𝔼 t : K, if a = t then f a else 0

theorem collision_gap (f g : K → ℝ) (values : ∀ a, |f a - g a| ≤ 1) :
    |collisionScore f - collisionScore g| ≤ (Fintype.card K : ℝ)⁻¹ := by
  unfold collisionScore
  have diag (a : K) (x : ℝ) :
      (𝔼 t : K, if a = t then x else 0) = (Fintype.card K : ℝ)⁻¹ * x := by simp [Finset.expect,NNRat.smul_def]
  simp_rw [diag]
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card K : ℝ)⁻¹)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (values a) (by positivity : 0 ≤ (Fintype.card K : ℝ)⁻¹)

variable (pre : Prefix K Q V Z M width) (H : Tables K Q V)
  (G : K × K → Tables K Q V)
  (same : ∀ (a : K × K) x, x ≠ .inl a.1 → x ≠ .inl a.2 →
    (G a).encode pre.mr pre.proof x = H.encode pre.mr pre.proof x)
  (post : K × K → M → Workspace K Q Z width →ₗᵢ[ℂ] EuclideanSpace ℂ Out)
  (event : K × K → M → Finset Out)

noncomputable def scheduledScore (table : K × K → Tables K Q V) (onCollision : K → ℝ) : ℝ :=
  (𝔼 a : K, 𝔼 t : K, ∑ m, measureProb (post (a,t) m (pre.branch (table (a,t)) m))
    (if a = t then ∅ else event (a,t) m)) + collisionScore onCollision

include same in
theorem scheduled_delay_bound (f g : K → ℝ) (values : ∀ a, |f a - g a| ≤ 1) :
    |scheduledScore pre post event G f - scheduledScore pre post event (fun _ => H) g| ≤
      2 * (MeasuredQueries.queries pre.schedule : ℝ) * Real.sqrt (2 / Fintype.card K) +
      (Fintype.card K : ℝ)⁻¹ := by
  have hide := measured_delay_bound pre H G same post (fun pair m => if pair.1 = pair.2 then ∅ else event pair m)
  unfold scheduledScore
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hide (collision_gap f g values))

end EchoOT.NativeSenderIdealTiming
