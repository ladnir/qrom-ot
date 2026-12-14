import EchoOT.Compressed.AsymLoss
import EchoOT.Compressed.AsymSplit39

/-! # Statistical error from the entropy margin -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev

open Cslib Cslib.Crypto EchoOT.BatchOT.General.Realization

theorem ratio (k : ℕ) :
    (Fintype.card (Obs k) : ℝ) * Fintype.card (Res k) / Fintype.card (Sel k) =
      1 / (2 : ℝ) ^ (4 * (k + 1)) := by
  have hc : Fintype.card (Res k) = 2 ^ width k := ZMod.card _
  have ho : Fintype.card (Obs k) = (2 ^ width k) ^ n k := by
    simp only [Obs, Fintype.card_fun, Fintype.card_fin, hc]
  simp only [ho, hc, Sel, bits_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_succ, ← pow_mul, samples, mul_comm (width k) (n k + 1), pow_add]
  field_simp

/-- The error for all output labels at one branch. -/
def rate (k : ℕ) : ℝ := label k / (2 : ℝ) ^ (2 * (k + 1))

theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := by
  unfold rate
  positivity

theorem rate_sq (k : ℕ) : rate k ^ 2 = (label k : ℝ)^2 *
    ((Fintype.card (Obs k) : ℝ) * Fintype.card (Res k) / Fintype.card (Sel k)) := by
  rw [ratio, rate, div_pow, ← pow_mul, mul_one_div]
  rw [show 2 * (k + 1) * 2 = 4 * (k + 1) by omega]

theorem rate_negligible : Negligible (fun k => (rate k).toNNReal) := by
  have hp : PolynomiallyBounded label := by
    unfold label tail rows n
    fun_prop
  apply negligible_of_le (AsymptoticLoss.div_two_pow_negligible hp)
  intro k
  apply Real.toNNReal_mono
  unfold rate
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end EchoOT.BatchOT.FS.Growing38.Regev
