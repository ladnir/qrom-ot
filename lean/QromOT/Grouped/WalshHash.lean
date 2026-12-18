import QromOT.Grouped.WalshPMF

/-! # A seeded extractor for low Walsh mass under the existing rank hypothesis -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Walsh
open Finset
open scoped Classical
set_option maxHeartbeats 600000


open Cslib.Probability Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {n d : ℕ} {U X : Type} [Fintype U] [Fintype X] [Nonempty X] [Nonempty U]
  (B : OutputFamily n d U) (x : X → Raw n d) (f : Raw n d → ℝ)

theorem average_image (F : Raw n d → ℝ) (hF : ∀ v, 0 ≤ F v) (hs : ∑ v, F v ≤ 1) :
    (∑ u, ((𝒰 U) u).toReal * ∑ w ∈ univ.erase 0, F (tr (B.map u) w)) ≤
      ((2 : ℝ)^d)⁻¹ := by
  have e (u : U) : (∑ w ∈ univ.erase 0, F (tr (B.map u) w)) =
      ∑ v, if v ∈ imageSet B u then F v else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, imageSet,
      sum_image (tr_inj (B.map u) (B.onto u)).injOn]
  simp only [e,uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,← mul_sum]
  rw [sum_comm]
  have ht : (∑ v, ∑ u, if v ∈ imageSet B u then F v else 0) * 2^d ≤ (Fintype.card U : ℝ) := by
    refine le_trans ?_ (mul_le_of_le_one_right (Nat.cast_nonneg _) hs)
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hF v)
    exact_mod_cast dual_rank B v
  have hu : 0 < (Fintype.card U : ℝ) := by positivity
  rw [← one_div ((2:ℝ)^d),le_div_iff₀ (by positivity),mul_assoc,inv_mul_le_iff₀ hu,mul_one]
  exact ht

/-- Both distributions reveal the public seed. The multiplier is the
probability that the original uniform raw vector passes the checks. -/
theorem extraction (σ : Bits n) (p : ℝ) (hp : 1 ≤ p) (hq : p ≤ 2)
    (hx : Represents x f) (hf : mass p f ≤ 1) :
    rate X (Fin n ⊕ Fin d) *
      dist ((𝒰 U).bind fun u => ((𝒰 X).map (fun a => σ + B.map u (x a))).map (u, ·))
        ((𝒰 U).bind fun u => (𝒰 (Bits n)).map (u, ·)) ≤
      ((2 : ℝ)^d)⁻¹ ^ ((1:ℝ)/p) / 2 := by
  let μ := fun u => (𝒰 X).map (fun a => σ + B.map u (x a))
  let r := rate X (Fin n ⊕ Fin d)
  have hr : 0 ≤ r := by unfold r rate; positivity
  let t := fun u => 2 * r * dist (μ u) (𝒰 (Bits n))
  have hu (u) : t u ^ p ≤ ∑ w ∈ univ.erase 0, |coeff f (tr (B.map u) w)| ^ p := by
    refine le_trans (dist_power (μ u) p r hp hq hr) (le_of_eq ?_)
    exact sum_congr rfl fun w _ => congrArg (fun a : ℝ => a^p) (mapped B x f hx u σ w)
  have hm := Real.arith_mean_le_rpow_mean univ (fun u => ((𝒰 U) u).toReal) t
    (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal _) (fun u _ => by unfold t; positivity) hp
  have ha := average_image B (fun v => |coeff f v| ^ p)
    (fun v => Real.rpow_nonneg (abs_nonneg _) p) hf
  have he : ∑ u, ((𝒰 U) u).toReal * t u ^ p ≤ ((2:ℝ)^d)⁻¹ :=
    le_trans (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hu u) ENNReal.toReal_nonneg)) ha
  have hh := hm.trans (Real.rpow_le_rpow (by positivity) he (by positivity))
  rw [dist_bind_pair,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans (le_of_eq ?_) hh
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun u _ => by unfold t r μ; ring

end QromOT.BatchOT.Grouped.Walsh
