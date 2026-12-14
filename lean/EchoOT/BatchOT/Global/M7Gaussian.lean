import EchoOT.BatchOT.Global.M6SenderAdvice
import EchoOT.Compressed.AsymLaw40
import EchoOT.Compressed.GaussianDistance42
import EchoOT.Compressed.GaussianTransfer42

/-! # Decision LWE with an independent auxiliary quantum state

On one matrix the noise replacement costs the number of samples times the
per-coordinate error. The same test and advice are used on the two laws.
-/

noncomputable section
namespace Cslib.Crypto
open Cslib.Probability
open scoped NNReal

theorem QuantumAdviceDecisionLWE.of_close_noise {n m w : ℕ → ℕ}
    {p q : ∀ k, PMF (ZMod (2 ^ w k))} {δ : ℕ → ℝ≥0}
    (hard : QuantumAdviceDecisionLWE n m w q)
    (hm : PolynomiallyBounded m) (hd : Negligible δ)
    (h : ∀ k, CloseTo (p k) (q k) (δ k)) :
    QuantumAdviceDecisionLWE n m w p := by
  intro advice D hD a ha
  refine negligible_of_le ((hd.polynomiallyBounded_mul hm).add (hard advice D hD a ha)) ?_
  intro k
  refine (Game.advantage_triangle _ _ _).trans (add_le_add ?_ (le_refl _))
  exact Game.advantage_bind_le_of_closeTo (LWE.noise_close (n := n) (m := m) (h k)) _

end Cslib.Crypto

namespace EchoOT.BatchOT.FS.Growing38.Regev

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open scoped NNReal

/-- Untruncated integer Gaussian error reduced modulo the public modulus. -/
def gaussianNoise (k : ℕ) : PMF (Rq k) :=
  (ZLattice.discreteGaussianInt (4 * ((k : ℝ) + 1)) (by positivity) 0).map
    (fun z : ℤ => (z : Rq k))

theorem gaussianNoise_close (k : ℕ) :
    CloseTo (sampledNoise k) (gaussianNoise k) (Gaussian42.error k) := by
  have hw : Real.sqrt ((Gaussian42.input k).sSq : ℝ) = 4 * ((k : ℝ) + 1) := by
    simp only [Gaussian42.input, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one]
    exact Real.sqrt_sq (by positivity)
  have he : Gaussian42.ideal k =
      ZLattice.discreteGaussianInt (4 * ((k : ℝ) + 1)) (by positivity) 0 := by
    unfold Gaussian42.ideal
    congr 1
  rw [sampledNoise_eq, gaussianNoise, ← he]
  exact (Gaussian42.close k).map _

theorem sampled_of_gaussian_lwe
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    QuantumAdviceDecisionLWE n samples width sampledNoise :=
  hard.of_close_noise samples_ppt.polynomiallyBounded Gaussian42.negligible_error gaussianNoise_close

end EchoOT.BatchOT.FS.Growing38.Regev
