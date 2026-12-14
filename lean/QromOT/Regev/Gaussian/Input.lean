import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D

/-! # Discrete Gaussian parameters for the growing encryption family -/
noncomputable section
namespace QromOT.BatchOT.FS.GaussianSampler
open Cslib Cslib.Probability

/-- Polynomial cap and precision for centered discrete Gaussian key errors. -/
def input (k : ℕ) : SampleZInput where
  sSq := ((4 : ℚ) * (k + 1)) ^ 2
  center := 0
  tail := k + 1
  prec := 8 * (2 * (k + 1) + 6)
  maxTrials := 16 * (2 * (k + 1) + 6) * (k + 1)

theorem spos (k : ℕ) : 0 < Real.sqrt ((input k).sSq : ℝ) := by
  simp only [input]
  positivity

/-- The untruncated error distribution in the hardness hypothesis. -/
def ideal (k : ℕ) : PMF ℤ :=
  ZLattice.discreteGaussianInt (Real.sqrt ((input k).sSq : ℝ)) (spos k) 0

end QromOT.BatchOT.FS.GaussianSampler
