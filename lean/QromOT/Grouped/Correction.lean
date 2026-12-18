import QromOT.Grouped.Mask
import QromOT.Grouped.Recovery

/-!
# Correction masking including the probability of passing

The uniform source is the subtype of passing inputs. It may depend on all
the check information but must be independent of the output matrix. We
charge the distance multiplied by the probability of entering this branch.
-/

noncomputable section

namespace QromOT.BatchOT.Grouped

open scoped Classical
open Cslib.Probability Cslib.Probability.PMF FS.Growing.Matrix
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {n d : ℕ}

/-- Joint law of the public matrix and correction, against the same matrix
with a fresh uniform correction. An empty accepting set contributes zero. -/
def correctionCost {X : Type*} [Fintype X] (encode : X → Raw n d)
    (shift : Seed n d → Bits n) : ℝ :=
  if h : Nonempty X then
    letI := h
    (Fintype.card X : ℝ) / 2^(n+d) *
      dist (seededHash (𝒰 (Seed n d)) (𝒰 X) (fun u x => shift u + B u (encode x)))
        ((𝒰 (Seed n d)).bind fun u => (𝒰 (Bits n)).map (u, ·))
  else 0

private theorem weighted_sqrt {m : ℝ} (hm : 0 < m) (hle : m ≤ 2^(n+d)) :
    m / 2^(n+d) * (Real.sqrt (2^n * m⁻¹) / 2) ≤ 1 / (2 * Real.sqrt (2^d)) := by
  have h : m * Real.sqrt (2^n * m⁻¹) * Real.sqrt (2^d) ≤ 2^(n+d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc
      _ = m * 2^(n+d) := by rw [pow_add]; field_simp
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hle (by positivity)
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, mul_comm 2 (Real.sqrt _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by norm_num)

/-- The loss is at most 2⁻ᵈᐟ²/2. There is no minimum acceptance probability. -/
theorem correction_bound {X : Type*} [Fintype X] {encode : X → Raw n d}
    (he : Function.Injective encode) (shift : Seed n d → Bits n) :
    correctionCost encode shift ≤ 1 / (2 * Real.sqrt (2^d)) := by
  unfold correctionCost
  split
  case isFalse => positivity
  case isTrue h =>
    let := h
    have hu : IsTwoUniversal (𝒰 (Seed n d)) (fun u x => shift u + B u (encode x)) :=
      IsUniversalHash.precompose (correction_universal shift) he
    have hm : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    have hle : (Fintype.card X : ℝ) ≤ 2^(n+d) := by
      have hcard := Fintype.card_le_of_injective encode he
      simp only [Raw, Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_fin] at hcard
      exact_mod_cast hcard
    have hmass : ∀ x, ((𝒰 X) x).toReal ≤ (Fintype.card X : ℝ)⁻¹ := by
      intro x
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    have hdist := hu.leftover_hash_of_mass_le (𝒰 X) hmass
    simp only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat] at hdist
    exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans (weighted_sqrt hm hle)

end QromOT.BatchOT.Grouped
