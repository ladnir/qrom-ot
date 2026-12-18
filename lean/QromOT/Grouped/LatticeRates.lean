import QromOT.Grouped.LatticeSound
import QromOT.Grouped.CorruptSender
import QromOT.Regev.Encoding.Basic

/-! # Negligible non-lattice terms for polynomial query counts -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Encoding General.Realization.AsymptoticLoss
open scoped NNReal

def Small (f : ℕ → ℝ) : Prop := Negligible (fun k => (f k).toNNReal)

namespace Small
variable {f g : ℕ → ℝ}

theorem add (hf : Small f) (hg : Small g) : Small (fun k => f k + g k) :=
  negligible_of_le (Negligible.add_fun hf hg) (fun _ => Real.toNNReal_add_le)

theorem scale (hf : Small f) {c : ℝ} (hc : 0 ≤ c) : Small (fun k => c * f k) := by
  unfold Small at *
  simpa only [Real.toNNReal_mul hc] using hf.const_mul c.toNNReal

theorem poly (hf : Small f) {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    Small (fun k => (p k : ℝ) * f k) := by
  unfold Small at *
  simpa only [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast] using
    hf.polynomiallyBounded_mul hp

theorem mono (hf : Small f) (h : ∀ k, g k ≤ f k) : Small g :=
  negligible_of_le hf fun k => Real.toNNReal_mono (h k)

theorem inv {D : ℕ → ℕ} (hd : ∀ k, 2 ^ k ≤ D k) :
    Small (fun k => 1 / (D k : ℝ)) := by
  apply Small.mono (f := fun k => 1 / (2 : ℝ)^k) rank_negligible
  intro k
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hd k

theorem read {q D : ℕ → ℕ} (hq : PolynomiallyBounded q) (hd : ∀ k, 2^k ≤ D k) :
    Small (fun k => (q k : ℝ) * 2 / √(D k : ℝ)) := by
  have h := Negligible.sqrt (Small.inv hd)
  refine negligible_of_le ((h.polynomiallyBounded_mul hq).const_mul 2) fun k =>
    Real.toNNReal_le_iff_le_coe.mpr ?_
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt,
    Real.coe_toNNReal _ (show 0 ≤ (D k : ℝ)⁻¹ by positivity),one_div,Real.sqrt_inv]
  exact le_of_eq (by ring)

end Small

theorem odd_size (k : ℕ) : 2 ^ k ≤ Fintype.card (Hidden.Odd (batch k)) := by
  have e : Hidden.Odd (batch k) ≃ Bits (FS.Growing.tail k) := Global.RegevField.oddEquiv scheme k
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (by unfold FS.Growing.tail; omega)

theorem nonzero_size (k : ℕ) : 2 ^ k ≤ Fintype.card (PadSwap.Shift (batch k).L) := by
  let f : Hidden.Odd (batch k) → PadSwap.Shift (batch k).L :=
    fun d => ⟨d.val,fun h => by have e := d.property; rw [h,map_zero] at e; exact zero_ne_one e⟩
  exact (odd_size k).trans (Fintype.card_le_of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun x : PadSwap.Shift (batch k).L => x.val) h)))

theorem pad_size (k : ℕ) : 2 ^ k ≤ Fintype.card (batch k).Pad := by
  change _ ≤ Fintype.card (Bits (n k * 2))
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)

theorem card_groups (k : ℕ) : Fintype.card (shape k).G = n k := Fintype.card_fin _
theorem card_branches (k : ℕ) : Fintype.card (shape k).A = 4 := by
  change Fintype.card (Fin 2 → ZMod 2) = _
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

theorem suffix_le (k : ℕ) : suffixLoss (shape k) (n k) ≤ √(1 / (2:ℝ)^k) := by
  apply max_le
  · rw [fewLoss,Fintype.card_fun,card_groups,card_branches,tiny,card_groups,card_branches]
    rw [show ((4+1)^2 / 4 : ℕ) = 6 by decide]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),one_div,← pow_mul,mul_comm (n k),pow_mul,
      ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k ≤ n k by unfold n; omega)
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 6 ^ n k)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · change Walsh.correctionLoss (Fin 2) _ ≤ _
    rw [Walsh.four_loss,one_div,Real.sqrt_eq_rpow,← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold n
    push_cast
    linarith

theorem sender_small {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Small (fun k => senderError (shape k) (n k) k (q k)) := by
  have hs : Small (fun k => suffixLoss (shape k) (n k)) := by
    refine negligible_of_le (Negligible.sqrt rank_negligible) fun k =>
      Real.toNNReal_le_iff_le_coe.mpr ?_
    rw [Real.coe_sqrt, Real.coe_toNNReal _ (by positivity)]
    exact suffix_le k
  exact Small.add (Small.add (fs_negligible hq) hs) (Small.read hq pad_size)

end QromOT.BatchOT.Grouped.Lattice
