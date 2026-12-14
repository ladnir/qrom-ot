module

public import QromOT.Concrete.Decoding.Moment

/-!
# The decoding failure bound: the rounding errors

The rounding error `RowDecode.rerr M z j` of `Q_M` for a uniform input `z ∈ ℤ_q` and a fixed coin
`j` is `(j - M/2) + W` with `W` uniform on `{-(q-1)/2, …, (q-1)/2}`, because `z ↦ M z + c` is a
bijection of `ℤ_q` when `M` is prime to `q`.

## Main results

* `sum_rerr_gen`, `sum_rerr`: the law of the rounding error for uniform `z`.
* `rerr_mgf_le`: the moment generating function of `rerr M z j / M` for uniform `z` and `j`, at
  either sign, is at most `gM M |s|`.
* `coprime_eight`, `coprime_360`: `8` and `360` are prime to `q`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset
open QromOT.BatchOT.Ring512 (q R)
open scoped BigOperators

/-- **The law of the rounding error**, for any modulus `n`: for uniform `z ∈ ℤ_n` and a fixed
coin `j`, `rerr M z j = (j - M/2) + ((n-1)/2 - i)` with `i` uniform on `Fin n`, since
`z ↦ M z + c` is a bijection of `ℤ_n` when `M` is prime to `n`. -/
theorem sum_rerr_gen {n : ℕ} [NeZero n] (M : ℕ) (hM : Nat.Coprime M n) (j : Fin M)
    (F : ℤ → ℝ) :
    ∑ z : ZMod n, F (RowDecode.rerr M z j) =
      ∑ i : Fin n, F (((j : ℤ) - (M / 2 : ℕ)) + (((n - 1) / 2 : ℕ) - (i : ℤ))) := by
  let c : ℤ := ((j : ℤ) - (M / 2 : ℕ)) + ((n - 1) / 2 : ℕ)
  let φ : ZMod n → Fin n := fun z => ⟨((M : ZMod n) * z + (c : ZMod n)).val, ZMod.val_lt _⟩
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun z w h => ?_, by simp [ZMod.card]⟩
    have h1 : (M : ZMod n) * z + c = (M : ZMod n) * w + c :=
      ZMod.val_injective n (congrArg Fin.val h)
    have hu : IsUnit (M : ZMod n) := (ZMod.isUnit_iff_coprime M n).2 hM
    exact hu.mul_left_cancel (add_right_cancel h1)
  refine Fintype.sum_bijective φ hφ _ _ fun z => ?_
  congr 1
  have e1 : (M : ZMod n) * z + (c : ZMod n) = (((M : ℤ) * (z.val : ℤ) + c : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hv : (((φ z : Fin n) : ℕ) : ℤ) = ((M : ℤ) * (z.val : ℤ) + c) % (n : ℤ) := by
    show ((((M : ZMod n) * z + (c : ZMod n)).val : ℕ) : ℤ) = _
    rw [e1, ZMod.val_intCast]
  rw [hv]
  simp only [RowDecode.rerr, c]
  ring_nf

/-- **The law of the rounding error.** For uniform `z ∈ ℤ_q` and a fixed coin `j`,
`rerr M z j = (j - M/2) + ((q-1)/2 - i)` with `i` uniform on `Fin q`: `z ↦ (M z̄ + c) mod q` is a
bijection since `M` is prime to `q`. -/
theorem sum_rerr (M : ℕ) [NeZero M] (hM : Nat.Coprime M q) (j : Fin M) (F : ℤ → ℝ) :
    ∑ z : ZMod q, F (RowDecode.rerr M z j) =
      ∑ i : Fin q, F (((j : ℤ) - (M / 2 : ℕ)) + (((q - 1) / 2 : ℕ) - (i : ℤ))) :=
  sum_rerr_gen M hM j F

/-- **Moment of the rounding error** `rerr M z j / M` for uniform `z` and `j`, at either sign.
`j - M/2` is the centred uniform on `M` points shifted by `-1/2` (`M` even), whence the factor
`exp(|s|/(2M))`. -/
theorem rerr_mgf_le (M : ℕ) [NeZero M] (hM : Nat.Coprime M q) (hMe : Even M) (s : ℝ) :
    (∑ z : ZMod q, ∑ j : Fin M, Real.exp (s * ((RowDecode.rerr M z j : ℝ) / M))) / (q * M) ≤
      gM M |s| := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hq0 : (0 : ℝ) < q := by norm_num
  set x : ℝ := s / M with hx
  have hM2 : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
    obtain ⟨r, hr⟩ := hMe
    rw [hr, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  have hq2 : (((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    norm_num [Ring512.q]
  set Q : ℝ := ∑ i : Fin q, Real.exp ((-x) * ((i : ℝ) - ((q : ℝ) - 1) / 2)) with hQdef
  have step : ∀ j : Fin M, ∑ z : ZMod q, Real.exp (s * ((RowDecode.rerr M z j : ℝ) / M)) =
      Real.exp (x * ((j : ℝ) - M / 2)) * Q := by
    intro j
    rw [sum_rerr M hM j (fun r => Real.exp (s * ((r : ℝ) / M))), hQdef, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    rw [hM2, hq2, hx]
    ring
  rw [sum_comm, sum_congr rfl fun j _ => step j, ← sum_mul]
  -- The coin part: a centred uniform on `M` points, shifted by `-1/2`.
  have hA : ∑ j : Fin M, Real.exp (x * ((j : ℝ) - M / 2)) ≤
      Real.exp (|x| / 2) * (M * cm M x) := by
    have e : ∑ j : Fin M, Real.exp (x * ((j : ℝ) - M / 2)) =
        Real.exp (-(x / 2)) * ∑ j : Fin M, Real.exp (x * ((j : ℝ) - ((M : ℝ) - 1) / 2)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [e]
    have h1 := centred_mgf_le M (NeZero.pos M) x
    rw [div_le_iff₀ hM0] at h1
    have h2 : Real.exp (-(x / 2)) ≤ Real.exp (|x| / 2) :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le x])
    have h3 : 0 ≤ ∑ j : Fin M, Real.exp (x * ((j : ℝ) - ((M : ℝ) - 1) / 2)) :=
      sum_nonneg fun j _ => (Real.exp_pos _).le
    calc Real.exp (-(x / 2)) * ∑ j : Fin M, Real.exp (x * ((j : ℝ) - ((M : ℝ) - 1) / 2))
        ≤ Real.exp (|x| / 2) * ∑ j : Fin M, Real.exp (x * ((j : ℝ) - ((M : ℝ) - 1) / 2)) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ ≤ Real.exp (|x| / 2) * (M * cm M x) := by
          rw [mul_comm (M : ℝ)]
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  -- The uniform part: a centred uniform on `q` points, read backwards.
  have hQ : Q ≤ q * cm q x := by
    have h1 := centred_mgf_le q (by norm_num) (-x)
    rw [div_le_iff₀ hq0, cm_neg] at h1
    rw [hQdef, mul_comm]
    exact h1
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => (Real.exp_pos _).le
  have hgM : gM M |s| = Real.exp (|x| / 2) * cm q x * cm M x := by
    have hax : |x| = |s| / M := by rw [hx, abs_div, abs_of_pos hM0]
    unfold gM
    rw [← cm_abs q x, ← cm_abs M x, hax, div_div, mul_comm (M : ℝ) 2]
  rw [div_le_iff₀ (by positivity), hgM]
  calc (∑ j : Fin M, Real.exp (x * ((j : ℝ) - M / 2))) * Q
      ≤ (Real.exp (|x| / 2) * (M * cm M x)) * (q * cm q x) :=
        mul_le_mul hA hQ hQ0 (mul_nonneg (Real.exp_pos _).le (mul_nonneg hM0.le (cm_nonneg _ _)))
    _ = Real.exp (|x| / 2) * cm q x * cm M x * (q * M) := by ring

/-- `8` is prime to `q`, since `q` is a prime larger than `8`. -/
theorem coprime_eight : Nat.Coprime 8 q :=
  ((Nat.Prime.coprime_iff_not_dvd Ring512.prime_q).2
    (Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num))).symm

/-- `360` is prime to `q`, since `q` is a prime larger than `360`. -/
theorem coprime_360 : Nat.Coprime 360 q :=
  ((Nat.Prime.coprime_iff_not_dvd Ring512.prime_q).2
    (Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num))).symm

end QromOT.BatchOT.DecBound
