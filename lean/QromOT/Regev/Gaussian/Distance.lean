import QromOT.Regev.Gaussian.Input
import CslibFrontier.Crypto.Negligible.Dyadic

/-! # Statistical error of the growing discrete Gaussian sampler -/

noncomputable section
namespace QromOT.BatchOT.FS.GaussianSampler

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-- Dyadic upper bound on the timeout, weight approximation and truncation errors. -/
def error (k : ℕ) : ℝ≥0 := 8 / 2 ^ k

theorem negligible_error : Negligible error := by
  unfold error
  simpa only [mul_one_div] using negligible_one_div_two_pow.const_mul (8 : ℝ≥0)

private theorem sqrt_eq (k : ℕ) :
    Real.sqrt ((input k).sSq : ℝ) = 4 * ((k : ℝ) + 1) := by
  simp only [input, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_one]
  exact Real.sqrt_sq (by positivity)

private theorem exp_neg_nat_le (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by
  rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_natCast_mul, one_div, ← inv_pow]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)

private theorem dual_mass_le (k : ℕ) :
    ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) ZLattice.intLatticeReal)
      (1 / Real.sqrt ((input k).sSq : ℝ)) 0 - 1 ≤ 1 / 2 := by
  refine ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal _ (spos k)
    1 (by norm_num) (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
    (1 / 2) (by norm_num) ?_
  rw [Module.finrank_self, pow_one, one_pow, mul_one]
  have hs : (16 : ℝ) ≤ (Real.sqrt ((input k).sSq : ℝ)) ^ 2 := by
    rw [sqrt_eq]
    nlinarith only [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  calc
    _ ≤ 2 * Real.exp (-3) := by
      gcongr
      have h := mul_le_mul Real.pi_gt_three.le hs (by norm_num) Real.pi_pos.le
      linarith only [h]
    _ ≤ 2 * (1 / (2 : ℝ) ^ (3 : ℕ)) := by
      have h := exp_neg_nat_le 3
      exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using h) (by norm_num)
    _ ≤ _ := by norm_num

private theorem timeout_le (k : ℕ) :
    (1 - 1 / (16 * (2 * (input k).tail + 6 : ℝ))) ^ (input k).maxTrials
      ≤ 1 / (2 : ℝ) ^ k := by
  let d : ℝ := 16 * (2 * (input k).tail + 6)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    linarith only [Nat.cast_nonneg (α := ℝ) (input k).tail]
  have hbase : 0 ≤ 1 - 1 / d := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa using hd1))
  have htrials : ((input k).maxTrials : ℝ) = d * ((k : ℝ) + 1) := by
    simp [input, d]
  change (1 - 1 / d) ^ (input k).maxTrials ≤ _
  calc
    _ ≤ (Real.exp (-(1 / d))) ^ (input k).maxTrials :=
      pow_le_pow_left₀ hbase (Real.one_sub_le_exp_neg (1 / d)) _
    _ = Real.exp (-(k + 1 : ℝ)) := by
      rw [← Real.exp_natCast_mul, htrials]
      congr 1
      field_simp
    _ ≤ 1 / (2 : ℝ) ^ (k + 1) := by simpa only [Nat.cast_add, Nat.cast_one] using exp_neg_nat_le (k + 1)
    _ ≤ 1 / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))

private theorem weight_le (k : ℕ) :
    (8 * (input k).tail + 24 : ℝ) / (2 : ℝ) ^ (input k).prec ≤ 1 / (2 : ℝ) ^ k := by
  let p : ℕ := 8 * (k + 1) + 24
  have hprec : (input k).prec = p + p := by simp only [input, p]; omega
  have hnum : (8 * (input k).tail + 24 : ℝ) = p := by simp [input, p]
  have hp : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  rw [hprec, hnum, pow_add]
  calc
    _ ≤ (2 : ℝ) ^ p / (2 ^ p * 2 ^ p) := div_le_div_of_nonneg_right hp (by positivity)
    _ = 1 / (2 : ℝ) ^ p := by field_simp
    _ ≤ 1 / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by dsimp only [p]; omega))

private theorem tail_le (k : ℕ) :
    (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) * (2 * Real.exp (-Real.pi * ((input k).tail : ℝ) ^ 2))
      ≤ 6 / (2 : ℝ) ^ k := by
  have ht : (k : ℝ) ≤ ((input k).tail : ℝ) ^ 2 := by
    simp only [input, Nat.cast_add, Nat.cast_one]
    nlinarith only [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  have hexp : -Real.pi * ((input k).tail : ℝ) ^ 2 ≤ -(k : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      (sq_nonneg ((input k).tail : ℝ))
    linarith only [ht, h]
  have h := (Real.exp_le_exp.mpr hexp).trans (exp_neg_nat_le k)
  calc
    _ = 6 * Real.exp (-Real.pi * ((input k).tail : ℝ) ^ 2) := by ring
    _ ≤ 6 * (1 / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- The strict sampler is statistically close to the untruncated integer Gaussian. -/
theorem close (k : ℕ) :
    CloseTo (ProbComp.eval (sampleZ (input k))) (ideal k) (error k : ℝ≥0∞) := by
  have hsSq : 0 < (input k).sSq := by simp only [input]; positivity
  have hs1 : 1 ≤ Real.sqrt ((input k).sSq : ℝ) := by
    rw [sqrt_eq]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have ht : 1 ≤ (input k).tail := by simp [input]
  have hp : 8 * (2 * (input k).tail + 6) ≤ 2 ^ (input k).prec := by
    change (input k).prec ≤ 2 ^ (input k).prec
    exact Nat.lt_two_pow_self.le
  have h := closeTo_eval_sampleZ_discreteGaussian (input k) hsSq hs1 ht
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) le_rfl (dual_mass_le k) hp
  have heq : (error k : ℝ≥0∞) = ENNReal.ofReal (8 / (2 : ℝ) ^ k) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  rw [heq]
  have hle := add_le_add (add_le_add (timeout_le k) (weight_le k)) (tail_le k)
  refine (show CloseTo (ProbComp.eval (sampleZ (input k))) (ideal k) _ from ?_).mono
    (ENNReal.ofReal_le_ofReal (hle.trans_eq (by ring)))
  simpa only [ideal, input, Rat.cast_zero] using h

end QromOT.BatchOT.FS.GaussianSampler
