module

public import QromOT.Concrete.Decoding.Formula
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The decoding failure bound: one-variable moments

Finite exponential-moment facts used by the pair moment bound.

## Main results

* `indicator_le_exp`: Chernoff, `1_{a ≤ x} ≤ exp (t (x - a))` for `t ≥ 0`.
* `cm_neg`, `cm_abs`, `cm_nonneg`: `cm m` is even and nonnegative.
* `centred_mgf_le`: the moment generating function of the centred uniform law on `m` points is
  at most `cm m x`; `tape_mgf_le` is the case `m = 133` (the tape coefficient).
* `valMinAbs_ternVal`, `cbd_mgf`: the signed `CBD₁` coefficient and its moment generating
  function `(1 + cosh c) / 2`.
* `sum_pi_prod`: independent coordinates factor a product function.
* `edge_norm_le` **(one edge)**: the squared `L²(ν ⊗ ν)` norm of `φ(t(εY + ε'Y'))`,
  `φ(x) = (1 + cosh x) / 2`, is at most `jsq g |t|` when `g` bounds the moment generating
  function of `Y`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset Cslib Cslib.Probability.PMF
open QromOT.BatchOT.Ring512 (q R)
open QromOT.BatchOT.Instance
open scoped BigOperators

/-- **Chernoff**: the indicator of `a ≤ x` is at most `exp (t (x - a))` for `t ≥ 0`. -/
theorem indicator_le_exp {x a t : ℝ} (ht : 0 ≤ t) :
    (if a ≤ x then (1 : ℝ) else 0) ≤ Real.exp (t * (x - a)) := by
  split_ifs with h
  · exact Real.one_le_exp (mul_nonneg ht (sub_nonneg.2 h))
  · exact (Real.exp_pos _).le

/-- `cm m` is even. -/
theorem cm_neg (m : ℕ) (x : ℝ) : cm m (-x) = cm m x := by
  unfold cm
  by_cases hx : x = 0
  · simp [hx]
  · simp only [neg_eq_zero, hx, ↓reduceIte]
    rw [show (m : ℝ) * -x / 2 = -(m * x / 2) by ring, Real.sinh_neg,
      show (m : ℝ) * -x = -(m * x) by ring, mul_neg, neg_div_neg_eq]

/-- `cm m` depends only on the absolute value. -/
theorem cm_abs (m : ℕ) (x : ℝ) : cm m |x| = cm m x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, cm_neg]

/-- `cm m` is nonnegative. -/
theorem cm_nonneg (m : ℕ) (x : ℝ) : 0 ≤ cm m x := by
  unfold cm
  split_ifs with hx
  · exact zero_le_one
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rcases lt_or_gt_of_ne hx with h | h
    · apply div_nonneg_of_nonpos
      · have : Real.sinh (m * x / 2) ≤ 0 :=
          Real.sinh_nonpos_iff.2 (by nlinarith)
        linarith
      · nlinarith
    · apply div_nonneg
      · have : 0 ≤ Real.sinh (m * x / 2) :=
          Real.sinh_nonneg_iff.2 (by positivity)
        linarith
      · positivity

/-- The telescoping identity behind the closed form of the centred uniform moment generating
function: `(e^{x/2} - e^{-x/2}) Σ_{i<m} e^{x(i - (m-1)/2)} = e^{mx/2} - e^{-mx/2}`. -/
theorem centred_sum_telescope (m : ℕ) (x : ℝ) :
    (Real.exp (x / 2) - Real.exp (-(x / 2))) *
        ∑ i : Fin m, Real.exp (x * ((i : ℝ) - ((m : ℝ) - 1) / 2)) =
      Real.exp (m * x / 2) - Real.exp (-(m * x / 2)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (x * ((i : ℝ) - ((m : ℝ) - 1) / 2))) m,
    mul_sum]
  have key : ∀ i ∈ range m,
      (Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (x * ((i : ℝ) - ((m : ℝ) - 1) / 2)) =
        Real.exp (x * (((i + 1 : ℕ) : ℝ) - m / 2)) - Real.exp (x * ((i : ℝ) - m / 2)) := by
    intro i _
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 2 <;> ring
  rw [sum_congr rfl key, sum_range_sub (fun i : ℕ => Real.exp (x * ((i : ℝ) - m / 2)))]
  push_cast
  congr 2 <;> ring

/-- **The centred uniform law on `m` points** (step 1): its moment generating function at `x`
is at most `cm m x = sinh(m x / 2) / (m x / 2)`. The sum is `sinh(m x/2) / sinh(x/2)`
(`centred_sum_telescope`), and `|sinh(x/2)| ≥ |x/2|`. -/
theorem centred_mgf_le (m : ℕ) (hm : 0 < m) (x : ℝ) :
    (∑ i : Fin m, Real.exp (x * ((i : ℝ) - ((m : ℝ) - 1) / 2))) / m ≤ cm m x := by
  set S := ∑ i : Fin m, Real.exp (x * ((i : ℝ) - ((m : ℝ) - 1) / 2)) with hS
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => (Real.exp_pos _).le
  have tel := centred_sum_telescope m x
  rw [← hS] at tel
  have hD : Real.exp (x / 2) - Real.exp (-(x / 2)) = 2 * Real.sinh (x / 2) := by
    rw [Real.sinh_eq]; ring
  have hN : Real.exp (m * x / 2) - Real.exp (-(m * x / 2)) = 2 * Real.sinh (m * x / 2) := by
    rw [Real.sinh_eq]; ring
  rw [hD, hN] at tel
  unfold cm
  split_ifs with hx
  · subst hx
    simp only [zero_mul, Real.exp_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hS]
    rw [div_self hm'.ne']
  · rcases lt_or_gt_of_ne hx with h | h
    · -- `x < 0`: `2 sinh(x/2) ≤ x`, so `x S ≥ 2 sinh(m x/2)`.
      have hsh : Real.sinh (x / 2) ≤ x / 2 := Real.sinh_le_self_iff.2 (by linarith)
      have h1 : 2 * Real.sinh (m * x / 2) ≤ x * S := by
        rw [← tel]; nlinarith
      have hmx : (m : ℝ) * x < 0 := by nlinarith
      have e : S / m * (m * x) = x * S := by field_simp
      rw [le_div_iff_of_neg hmx, e]
      exact h1
    · -- `x > 0`: `x ≤ 2 sinh(x/2)`, so `x S ≤ 2 sinh(m x/2)`.
      have hsh : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
      have h1 : x * S ≤ 2 * Real.sinh (m * x / 2) := by
        rw [← tel]; nlinarith
      have hmx : 0 < (m : ℝ) * x := by positivity
      have e : S / m * (m * x) = x * S := by field_simp
      rw [le_div_iff₀ hmx, e]
      exact h1

/-- **The tape coefficient** `v - 66`, `v` uniform on `Fin 133`: its moment generating function
at `s` is at most `gy |s|`. -/
theorem tape_mgf_le (s : ℝ) :
    (∑ v : Fin 133, Real.exp (s * ((v : ℝ) - 66))) / 133 ≤ gy |s| := by
  have h := centred_mgf_le 133 (by norm_num) s
  rw [gy, cm_abs]
  have e : (((133 : ℕ) : ℝ) - 1) / 2 = 66 := by norm_num
  rw [e] at h
  exact_mod_cast h

/-- The signed lift of a `CBD₁` coefficient: index `i` names the coefficient `i - 1`. -/
theorem valMinAbs_ternVal (i : Fin 3) : (ternVal i).valMinAbs = (i : ℤ) - 1 := by
  rw [ZMod.valMinAbs_spec]
  fin_cases i <;> simp [ternVal]

/-- The moment generating function of `CBD₁` at `c` is `(1 + cosh c) / 2`. -/
theorem cbd_mgf (c : ℝ) :
    average tern (fun i => Real.exp (c * ((i : ℝ) - 1))) = (1 + Real.cosh c) / 2 := by
  simp only [average, Fin.sum_univ_three, tern_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [Real.cosh_eq]
  norm_num
  ring

/-- **Independent coordinates**: a product function averages, under a product weight, to the
product of the one-coordinate averages. -/
theorem sum_pi_prod {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    (w : X → ℝ) (f : ι → X → ℝ) :
    ∑ x : ι → X, (∏ i, w (x i)) * ∏ i, f i (x i) = ∏ i, ∑ a, w a * f i a := by
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => w a * f i a)).symm

/-- `φ(x)² = (3 + 4 cosh x + cosh 2x) / 8` for `φ(x) = (1 + cosh x) / 2`. -/
theorem phi_sq (z : ℝ) :
    ((1 + Real.cosh z) / 2) ^ 2 = (3 + 4 * Real.cosh z + Real.cosh (2 * z)) / 8 := by
  rw [Real.cosh_two_mul]
  linear_combination (1 / 8 : ℝ) * Real.cosh_sq z

/-- The `cosh` moment of one edge: `E cosh(u(εY + ε'Y')) ≤ g(|u|)²` for independent copies
`Y, Y'` of law `ν` whose moment generating function at `s` is at most `g |s|`. -/
theorem sum_cosh_le {X : Type*} [Fintype X] (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (Y : X → ℝ) (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, ∑ x, ν x * Real.exp (s * Y x) ≤ g |s|)
    (u ε ε' : ℝ) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∑ a, ∑ b, ν a * ν b * Real.cosh (u * (ε * Y a + ε' * Y b)) ≤ g |u| ^ 2 := by
  set Mg : ℝ → ℝ := fun s => ∑ x, ν x * Real.exp (s * Y x) with hMg
  have hM0 : ∀ s, 0 ≤ Mg s := fun s => sum_nonneg fun x _ => mul_nonneg (hν x) (Real.exp_pos _).le
  have habs : ∀ e : ℝ, (e = 1 ∨ e = -1) → |u * e| = |u| ∧ |-(u * e)| = |u| := by
    rintro e (rfl | rfl) <;> simp
  have key : ∀ a b, ν a * ν b * Real.cosh (u * (ε * Y a + ε' * Y b)) =
      ((ν a * Real.exp ((u * ε) * Y a)) * (ν b * Real.exp ((u * ε') * Y b)) +
        (ν a * Real.exp ((-(u * ε)) * Y a)) * (ν b * Real.exp ((-(u * ε')) * Y b))) / 2 := by
    intro a b
    have h1 : Real.exp (u * (ε * Y a + ε' * Y b)) =
        Real.exp ((u * ε) * Y a) * Real.exp ((u * ε') * Y b) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(u * (ε * Y a + ε' * Y b))) =
        Real.exp ((-(u * ε)) * Y a) * Real.exp ((-(u * ε')) * Y b) := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.cosh_eq, h1, h2]; ring
  have hsum : ∑ a, ∑ b, ν a * ν b * Real.cosh (u * (ε * Y a + ε' * Y b)) =
      (Mg (u * ε) * Mg (u * ε') + Mg (-(u * ε)) * Mg (-(u * ε'))) / 2 := by
    simp only [hMg, sum_mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => key a b
  rw [hsum]
  obtain ⟨h1, h2⟩ := habs ε hε
  obtain ⟨h3, h4⟩ := habs ε' hε'
  have b1 : Mg (u * ε) ≤ g |u| := h1 ▸ hg _
  have b2 : Mg (u * ε') ≤ g |u| := h3 ▸ hg _
  have b3 : Mg (-(u * ε)) ≤ g |u| := h2 ▸ hg _
  have b4 : Mg (-(u * ε')) ≤ g |u| := h4 ▸ hg _
  have p1 := mul_le_mul b1 b2 (hM0 _) ((hM0 _).trans b1)
  have p2 := mul_le_mul b3 b4 (hM0 _) ((hM0 _).trans b3)
  nlinarith

/-- **One edge.** For `Y` whose moment generating function at `s` is at most `g |s|`, the
squared `L²(ν ⊗ ν)` norm of `φ(t(εY + ε'Y'))`, `φ(x) = (1 + cosh x)/2`, is at most `J_g(|t|)²`
(`jsq g |t|`): `φ² = (3 + 4 cosh x + cosh 2x)/8` and `sum_cosh_le` at `t` and `2t`. -/
theorem edge_norm_le {X : Type*} [Fintype X] (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (Y : X → ℝ) (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, ∑ x, ν x * Real.exp (s * Y x) ≤ g |s|)
    (t ε ε' : ℝ) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    ∑ a, ∑ b, ν a * ν b * ((1 + Real.cosh (t * (ε * Y a + ε' * Y b))) / 2) ^ 2 ≤ jsq g |t| := by
  have hone : ∑ a, ∑ b, ν a * ν b = 1 := by rw [← sum_mul_sum, hν1, one_mul]
  have e : ∑ a, ∑ b, ν a * ν b * ((1 + Real.cosh (t * (ε * Y a + ε' * Y b))) / 2) ^ 2 =
      3 / 8 * (∑ a, ∑ b, ν a * ν b) +
        1 / 2 * (∑ a, ∑ b, ν a * ν b * Real.cosh (t * (ε * Y a + ε' * Y b))) +
        1 / 8 * (∑ a, ∑ b, ν a * ν b * Real.cosh ((2 * t) * (ε * Y a + ε' * Y b))) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [phi_sq, mul_assoc 2 t]
    ring
  rw [e, hone]
  have c1 := sum_cosh_le ν hν Y g hg t ε ε' hε hε'
  have c2 := sum_cosh_le ν hν Y g hg (2 * t) ε ε' hε hε'
  rw [abs_mul, abs_two] at c2
  unfold jsq
  linarith

end QromOT.BatchOT.DecBound
