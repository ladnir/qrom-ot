import QromOT.Grouped.EightCounts
import QromOT.Grouped.Suffix

/-! # Correction loss with three choice bits per group

Both branches of the passing-set argument give at most 2⁻⁴⁰ for the
65- and 108-group schedules. The 107-group proposal would require a
different estimate for the large passing sets.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.EightCounts
set_option maxHeartbeats 500000

theorem correction {I : Type} [Fintype I] (h : Fintype.card I = 3) (d : ℕ) :
    Walsh.correctionLoss I d = (2:ℝ)^(-1 - (7:ℝ)*d/12) := by
  have e : Walsh.order I = 12/7 := by simp [Walsh.order,Walsh.eightExponent,h]
  rw [Walsh.correctionLoss,e, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -1 - (7:ℝ)*d/12 = -(d:ℝ)*(1/(12/7)) - 1 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]

variable {P : Params} {S : Shape P} {D : P.Sound} {g k m : ℕ}

theorem suffix (a : Sizes S D g k m)
    (h : (g,P.n) = (65,128) ∨ (g,P.n) = (108,256)) :
    suffixLoss S D.s ≤ (2:ℝ)⁻¹ ^ 40 := by
  have hd := Fintype.card_congr (S.coord.trans D.rowSplit)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    a.groups_eq,a.width] at hd
  simp only [Prod.mk.injEq] at h
  unfold suffixLoss
  apply max_le
  · unfold fewLoss tiny
    rw [Fintype.card_fun,a.groups_eq,a.branches,div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rcases h with ⟨rfl,-⟩|⟨rfl,-⟩ <;> norm_num
  · rw [correction a.width, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd' : 67 ≤ D.s := by omega
    have : (67:ℝ) ≤ (D.s:ℝ) := by exact_mod_cast hd'
    norm_num
    linarith

end QromOT.BatchOT.Grouped.Shape.EightCounts
