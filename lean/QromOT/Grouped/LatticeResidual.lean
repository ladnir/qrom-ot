import QromOT.Grouped.LatticeRates
import QromOT.Grouped.PublicBody
import QromOT.Grouped.Chain

/-! # Negligibility of the honest and corrupt-receiver statistical terms -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Encoding Cslib.Crypto.Protocols.UC.Quantum.FreshPair

def cutoff (k : ℕ) := (rowBound k).τ

theorem positive (k : ℕ) : 0 < cutoff k := by
  change 0 < (label k : ℝ) / (2 : ℝ) ^ (2 * (k + 1))
  have : 0 < label k := Nat.succ_pos _
  positivity

theorem cutoff_small : Small cutoff := rate_negligible

variable {q : ℕ → ℕ}

theorem honest_small (hq : PolynomiallyBounded q) :
    Small (fun k => PublicRun.publicCost (rowBound k) (shape k) (q k)) := by
  have h : Small (fun k => PublicRun.rate (rowBound k) (shape k)) := by
    simp only [PublicRun.rate,card_groups,card_branches,Nat.cast_ofNat]
    exact (cutoff_small.scale (by norm_num : (0:ℝ) ≤ 4)).poly n_ppt.polynomiallyBounded
  have h₁ := Small.read hq nonzero_size
  have h₂ := Small.read hq odd_size
  exact h.add (((h₁.add (h₂.scale (by norm_num : (0:ℝ) ≤ 4))).add h₁).add h)

private theorem fresh_upper (Q : ℕ) :
    0 ≤ freshLoss Q ∧ freshLoss Q ≤ ((4 * (Q+1) * (1+Q^2) : ℕ) : ℝ) := by
  rw [freshLoss_eq]
  by_cases h : Q = 0
  · subst Q; norm_num
  rw [ite_eq_right h]
  have h₁ : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  push_cast
  have h₂ : 0 ≤ 1 + (Q:ℝ) * (Q-1) :=
    add_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr h₁))
  exact ⟨mul_nonneg (by linarith) h₂,mul_le_mul (by linarith) (by nlinarith) h₂ (by positivity)⟩

private theorem clipped (k Q : ℕ) :
    (√((rowBound k).τ ^ 2 / (4 * cutoff k)) + √((Q : ℝ) / Fintype.card (batch k).Pad)) ^ 2 ≤
      cutoff k + 2 * ((Q : ℝ) / Fintype.card (batch k).Pad) := by
  let b := (Q : ℝ) / Fintype.card (batch k).Pad
  have ht := positive k
  have hb : 0 ≤ b := by unfold b; positivity
  have eq : (rowBound k).τ ^ 2 / (4 * cutoff k) = cutoff k / 4 := by
    change cutoff k ^ 2 / (4 * cutoff k) = _
    field_simp
  rw [eq]
  change (√(cutoff k / 4) + √b) ^ 2 ≤ cutoff k + 2 * b
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ cutoff k / 4),Real.sq_sqrt hb,
    sq_nonneg (√(cutoff k / 4) - √b),ht]

theorem tails_small (hq : PolynomiallyBounded q) :
    Small (fun k => (shape k).tailLoss (rowBound k) (q k) (cutoff k)) := by
  have hpad : Small (fun k => (q k : ℝ) / Fintype.card (batch k).Pad) := by
    simpa only [← div_eq_mul_one_div] using (Small.inv pad_size).poly hq
  have hpoly : PolynomiallyBounded (fun k => 4 * (q k + 1) * (1 + q k ^ 2)) := by fun_prop
  have h := (cutoff_small.add (hpad.scale (by norm_num : (0:ℝ) ≤ 2))).poly hpoly
  have h' := ((cutoff_small.scale (by norm_num : (0:ℝ) ≤ 3)).add
    (h.scale (by norm_num : (0:ℝ) ≤ 6))).poly n_ppt.polynomiallyBounded
  refine h'.mono fun k => ?_
  rw [tailLoss,card_groups,card_branches]
  norm_num only [show (4-1:ℕ) = 3 by decide,Nat.cast_ofNat,show (4:ℝ)*3/2 = 6 by norm_num]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul (fresh_upper _).2 (clipped k _)
      (sq_nonneg _) (by positivity)) (by norm_num))) (by positivity)

theorem receiver_small (hq : PolynomiallyBounded q) :
    Small (fun k => Transcript.receiverError (shape k) (rowBound k) (q k) (cutoff k)) := by
  have hs : ∀ k, 2^k ≤ Fintype.card (batch k).Salt := by
    intro k
    change _ ≤ Fintype.card (Bits (2*k))
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ho : ∀ k, 2^k ≤ Fintype.card (batch k).OutSalt := by
    intro k
    change _ ≤ Fintype.card (Bits (n k))
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have h := tails_small hq
  have two : (0:ℝ) ≤ 2 := by norm_num
  exact ((Small.read hq hs).scale two).add
    ((h.add (((Small.read hq nonzero_size).scale two).add h)).add
      (((Small.read hq ho).scale two).add (Small.read hq odd_size)))

end QromOT.BatchOT.Grouped.Lattice
