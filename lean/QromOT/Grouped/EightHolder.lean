import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import QromOT.Common.Basic

/-! # Finite Hölder with inactive factors -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open scoped BigOperators
variable {K X : Type} [Fintype K] [Fintype X] [Nonempty X]

private theorem tangent (z y : ℝ) (hz : 0 < z) (hy : 0 < y) :
    z * (log y - log z) ≤ y-z := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hz)
  rw [Real.log_div hy.ne' hz.ne'] at h
  rw [mul_comm, ← le_div_iff₀ hz]
  rwa [sub_div,div_self hz.ne']

private theorem ratio_le (r : K → ℝ) (hp : ∀ i, 0 < r i) (S : Finset K)
    (hi : ∀ i ∉ S, r i = 1) {D : ℕ} (hc : S.card ≤ D) :
    (D:ℝ) * ((∏ i, r i) - 1) ≤ ∑ i, ((r i)^D - 1) := by
  let z := ∏ i, r i
  have hz : 0 < z := prod_pos fun i _ => hp i
  have he : ∑ i ∈ S, log (r i) = log z := by
    unfold z
    rw [Real.log_prod (fun i _ => (hp i).ne')]
    exact sum_subset (subset_univ S) (by intro i _ h; rw [hi i h, log_one])
  have t := sum_le_sum (s:=S) fun i _ => tangent z ((r i)^D) hz (pow_pos (hp i) D)
  simp only [Real.log_pow,← mul_sum,sum_sub_distrib,he,sum_const,nsmul_eq_mul] at t
  have e := mul_le_mul_of_nonneg_left (tangent z 1 hz one_pos)
    (show (0:ℝ) ≤ D - (S.card : ℝ) from sub_nonneg.mpr (by exact_mod_cast hc))
  rw [Real.log_one] at e
  rw [← sum_subset (subset_univ S) (by intro i _ h; rw [hi i h,one_pow,sub_self]),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  change (D:ℝ) * (z - 1) ≤ _
  linarith only [t,e]

def avgRoot (D : ℕ) (f : X → ℝ) := exp (log (𝔼 a, (f a)^D) / D)

theorem avgRoot_pow {D : ℕ} (hd : 0 < D) {f : X → ℝ} (hp : ∀ x, 0 < f x) :
    (avgRoot D f)^D = 𝔼 x, (f x)^D := by
  have h : 0 < (𝔼 x, (f x)^D) := expect_pos (fun x _ => pow_pos (hp x) _) univ_nonempty
  have hd' : (D:ℝ) ≠ 0 := by positivity
  rw [avgRoot,← Real.exp_natCast_mul,mul_div_cancel₀ _ hd',exp_log h]

theorem holder_step (f : K → X → ℝ) (hp : ∀ i a, 0 < f i a) (S : Finset K)
    (hi : ∀ i ∉ S, ∀ a b, f i a = f i b)
    {D : ℕ} (hd : 0 < D) (hc : S.card ≤ D) :
    (𝔼 a, ∏ i, f i a) ≤ ∏ i, avgRoot D (f i) := by
  let r (i : K) (a : X) := f i a / avgRoot D (f i)
  have hR (i : K) : 0 < avgRoot D (f i) := exp_pos _
  have hr (i : K) : (𝔼 a, (r i a)^D) = 1 := by
    simp only [r,div_pow,← expect_div,avgRoot_pow hd (hp i)]
    exact div_self (expect_pos (fun a _ => pow_pos (hp i a) D) univ_nonempty).ne'
  have hfix (i : K) (h : i ∉ S) (a : X) : r i a = 1 := by
    suffices t : avgRoot D (f i) = f i a by
      unfold r
      exact (div_eq_one_iff_eq (hR i).ne').mpr t.symm
    apply pow_left_inj₀ (hR _).le (hp i a).le hd.ne' |>.mp
    rw [avgRoot_pow hd (hp i)]
    exact (expect_congr rfl (fun b _ => congrArg (· ^ D) (hi i h b a))).trans
      (Fintype.expect_const _)
  have H := expect_le_expect (s:=univ) fun a _ =>
    ratio_le (fun i => r i a) (fun i => div_pos (hp i a) (hR i)) S
      (fun i h => hfix i h a) hc
  rw [expect_sum_comm,← mul_expect] at H
  simp only [expect_sub_distrib,hr,Fintype.expect_const,sub_self,sum_const_zero] at H
  have ht := sub_nonpos.mp (nonpos_of_mul_nonpos_right H (by positivity : 0 < (D:ℝ)))
  simp only [r,prod_div_distrib,← expect_div] at ht
  exact (div_le_one (prod_pos fun i _ => hR i)).mp ht

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
