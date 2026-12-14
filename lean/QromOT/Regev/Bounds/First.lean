import QromOT.Global.Security.SenderUC
import CslibFrontier.Crypto.Negligible.Dyadic

/-! # The first-flight charge for a growing pad alphabet -/

noncomputable section
namespace QromOT.BatchOT.Global.RegevRate

open Cslib Cslib.Crypto QromOT.BatchOTq
open scoped NNReal

theorem firstLoss_le (P : Params) (q : ℕ) (hpad : 0 < Fintype.card P.Pad)
    (hnonce : 0 < Fintype.card (FirstNonce P)) :
    OTSecurity.firstLoss P q ≤ 2 * (q : ℝ) / √(Fintype.card P.Pad : ℝ) := by
  have hp : 0 < (Fintype.card P.Pad : ℝ) := by exact_mod_cast hpad
  have hn : 0 < (Fintype.card (FirstNonce P) : ℝ) := by exact_mod_cast hnonce
  have hc' : firstCover P * Fintype.card P.Pad ≤ Fintype.card (FirstNonce P) :=
    Nat.div_mul_le_self _ _
  have hc : (Fintype.card P.Pad : ℝ) * (firstCover P : ℝ) ≤
      (Fintype.card (FirstNonce P) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast hc'
  have hs : √(Fintype.card P.Pad : ℝ) * √(firstCover P : ℝ) ≤
      √(Fintype.card (FirstNonce P) : ℝ) := by
    rw [← Real.sqrt_mul hp.le]
    exact Real.sqrt_le_sqrt hc
  unfold OTSecurity.firstLoss
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hn) (Real.sqrt_pos.2 hp)).2
  calc
    _ = (2 * (q : ℝ)) * (√(Fintype.card P.Pad : ℝ) * √(firstCover P : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem firstLoss_negligible {F : ℕ → Params} {b : ℕ → ℕ}
    (hb : PolynomiallyBounded b) (hpad : ∀ k, 2 ^ k ≤ Fintype.card (F k).Pad)
    (hnonce : ∀ k, 0 < Fintype.card (FirstNonce (F k))) :
    Negligible (fun k => (OTSecurity.firstLoss (F k) (b k)).toNNReal) := by
  have h : Negligible (fun k => ((Fintype.card (F k).Pad : ℝ≥0)⁻¹)) := by
    apply negligible_of_le negligible_inv_two_pow
    intro k
    have hc : (2 : ℝ≥0) ^ k ≤ Fintype.card (F k).Pad := by exact_mod_cast hpad k
    exact inv_anti₀ (by positivity) hc
  apply negligible_of_le ((h.sqrt.polynomiallyBounded_mul hb).const_mul 2)
  intro k
  apply Real.toNNReal_le_iff_le_coe.mpr
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt,
    NNReal.coe_inv, Real.sqrt_inv]
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact firstLoss_le (F k) (b k) ((by positivity : 0 < 2 ^ k).trans_le (hpad k)) (hnonce k)

end QromOT.BatchOT.Global.RegevRate
