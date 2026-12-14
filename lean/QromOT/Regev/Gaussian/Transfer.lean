import CslibFrontier.Crypto.Computational.LWE.QuantumWord
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-! # Replacing the error law in a word-input decision-LWE assumption -/

noncomputable section
namespace Cslib.Crypto

open Cslib.Probability
open scoped NNReal

/-- Only the independent error coordinates of the real challenge change. -/
theorem LWE.publicMatrixLaw_close {R : Type} [CommRing R] [Fintype R] [Nonempty R]
    (n m : ℕ) {p q : PMF R} {δ : ℝ≥0} (h : CloseTo p q δ) :
    CloseTo (publicMatrixLaw n m p) (publicMatrixLaw n m q)
      (↑((m : ℝ≥0) * δ) : ENNReal) := by
  unfold publicMatrixLaw
  apply CloseTo.bind_right
  intro s _
  apply CloseTo.bind_right
  intro A _
  apply CloseTo.bind_left
  apply closeTo_coe_iff_dist_le.mpr
  refine (PMF.dist_pi_le_sum _ _).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (closeTo_coe_iff_dist_le.mp h) (by positivity)

/-- Encoding the challenge as a classical word preserves the same bound. -/
theorem LWE.noise_close {n m w : ℕ → ℕ} {p q : ∀ k, PMF (ZMod (2 ^ w k))}
    {k : ℕ} {δ : ℝ≥0} (h : CloseTo (p k) (q k) δ) :
    CloseTo (realEnsemble n m w p k) (realEnsemble n m w q k)
      (↑((m k : ℝ≥0) * δ) : ENNReal) :=
  (publicMatrixLaw_close (n k) (m k) h).map Matrix.toBinary

/-- A sampler with negligible error per coordinate preserves ordinary QPT hardness.
This costs at most the sample count times that error for the same test and advice. -/
theorem NonuniformQPTDecisionLWE.of_close_noise {n m w : ℕ → ℕ}
    {p q : ∀ k, PMF (ZMod (2 ^ w k))} {δ : ℕ → ℝ≥0}
    (hard : NonuniformQPTDecisionLWE n m w q)
    (hm : PolynomiallyBounded m) (hd : Negligible δ)
    (h : ∀ k, CloseTo (p k) (q k) (δ k)) :
    NonuniformQPTDecisionLWE n m w p := by
  intro D hD a ha
  refine negligible_of_le ((hd.polynomiallyBounded_mul hm).add (hard D hD a ha)) ?_
  intro k
  refine (Game.advantage_triangle _ _ _).trans (add_le_add ?_ (le_refl _))
  exact Game.advantage_bind_le_of_closeTo (LWE.noise_close (n := n) (m := m) (h k)) _

end Cslib.Crypto
