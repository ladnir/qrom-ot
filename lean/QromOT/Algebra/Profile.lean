module

public import Mathlib.Algebra.Order.Field.Basic

public import QromOT.Algebra.Label
public import QromOT.Algebra.PassingSet
public import QromOT.Algebra.CheckCode
public import QromOT.Algebra.Separation
public import QromOT.Algebra.OutputMap
public import QromOT.Concrete.Field64

/-!
# The concrete profile of the batch oblivious transfer

The protocol uses `N = 169` raw rows, `n = 128` outputs, `s = 41 = N - n` extra rows,
`m = 1989` checks with `k = 3` packed coefficients in `GF(2⁶⁴)`, and 272-bit labels whose
public bit is the first coordinate. This file instantiates the generic results at these
parameters:

* `separation_169`, `affine_outside_bad_169`: the fresh checks separate every pair of raw
  choices that needs it, except on a set of coins of density `C(2^169, 2) (7/8)^1985`;
* `rank_loss_128`: the rank-loss bound of the output map with `|F| = 2⁶⁴`;
* `card_ker_pi0`, `zero_difference_272`: the tweak term `169 / 2^271`;
* `dot_Brow`, `honest_output_Brow`, `honest_check_col`: output rows and check columns as
  binary vectors over the raw rows;
* `dAff_le`, `dAff_pow`: the constant `d_aff < 2^(-40.933)`, by exact rational arithmetic;
* `sender_statistical_term`: the three probabilities in `ℚ` and their sum `≤ d_aff`.
-/

@[expose] public section

namespace QromOT.BatchOT.Profile

open Finset Field64

open scoped Classical

/-! ### (J0) Rows and labels -/

/-- The raw rows: the first 128 indices are the identity block of `B = [I | U]`, the last 41
are the extra rows. -/
def rows : Fin 169 ≃ Fin 128 ⊕ Fin 41 := (finSumFinEquiv (m := 128) (n := 41)).symm

@[simp] theorem rows_symm_inl (i : Fin 128) : rows.symm (Sum.inl i) = Fin.castAdd 41 i := rfl

@[simp] theorem rows_symm_inr (k : Fin 41) : rows.symm (Sum.inr k) = Fin.natAdd 128 k := rfl

theorem rows_of_lt (i : Fin 169) (h : (i : ℕ) < 128) : rows i = Sum.inl ⟨i, h⟩ := by
  apply rows.symm.injective
  rw [Equiv.symm_apply_apply, rows_symm_inl]
  rfl

theorem rows_of_ge (i : Fin 169) (h : 128 ≤ (i : ℕ)) :
    rows i = Sum.inr ⟨i - 128, by omega⟩ := by
  apply rows.symm.injective
  rw [Equiv.symm_apply_apply, rows_symm_inr]
  ext
  simp only [Fin.natAdd, Fin.val_mk]
  omega

theorem card_label : Fintype.card Label = 2 ^ 272 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem pi0_surjective : Function.Surjective pi0 := fun v =>
  ⟨Pi.single 0 v, by simp [pi0]⟩

/-! ### (J1) Separation by the 1989 checks -/

/-- The coins `(β, g)` for which some pair of raw choices that needs separation escapes every
check. -/
noncomputable def badCoins (c0 D : Fin 169 → Label) : Finset (Separation.Coins F64 Label 1989) :=
  univ.filter fun ω : Separation.Coins F64 Label 1989 => ∃ b b', NeedsSeparation pi0 D b b' ∧
    ¬ Separated pi0 (Separation.col pack169 point ω.1) ω.2 c0 D b b'

/-- (J1) The union bound of `Separation.all_pairs_separated` at the protocol's parameters. -/
theorem separation_169 (c0 D : Fin 169 → Label) :
    (badCoins c0 D).card * 8 ^ 1985 ≤
      Nat.choose (2 ^ 169) 2 * 7 ^ 1985 * Fintype.card (Separation.Coins F64 Label 1989) := by
  have h := Separation.all_pairs_separated pi0 pack169 point c0 D pack169_injective
    point_injective
  rw [Fintype.card_fin, show 1989 - 2 * (3 - 1) = 1985 from rfl] at h
  exact h

/-- (J1) Outside `badCoins` the passing set is affine. -/
theorem affine_outside_bad_169 (c0 D : Fin 169 → Label) (hD : ∀ i, D i ≠ 0)
    {ω : Separation.Coins F64 Label 1989} (hω : ω ∉ badCoins c0 D)
    (T : Fin 1989 → ZMod 2 → ZMod 2) {bstar : Fin 169 → ZMod 2}
    (hb : Passes pi0 (Separation.col pack169 point ω.1) ω.2 T c0 D bstar) :
    ∃ K : Submodule (ZMod 2) (Fin 169 → ZMod 2),
      (∀ b, Passes pi0 (Separation.col pack169 point ω.1) ω.2 T c0 D b ↔ b - bstar ∈ K) ∧
      (K ≠ ⊥ → ∃ Dstar, pi0 Dstar = 1 ∧ ∀ w, w ∈ K ↔
        (∀ i, w i ≠ 0 → D i = Dstar) ∧ ∀ j, dot (Separation.col pack169 point ω.1 j) w = 1 →
          T j (pi0 (checkLabel (Separation.col pack169 point ω.1) c0 D j bstar) + 1) =
            ω.2 j (pi0 (checkLabel (Separation.col pack169 point ω.1) c0 D j bstar) + 1)
              (checkLabel (Separation.col pack169 point ω.1) c0 D j bstar + Dstar)) :=
  Separation.affine_outside_bad pi0 pack169 point c0 D hD hω T hb

/-! ### (J2) Rank loss of the output map -/

/-- (J2) `OutputMap.rank_loss` at `GF(2⁶⁴)`, `n = 128`, `s = 41`. -/
theorem rank_loss_128 (K : Submodule (ZMod 2) (Fin 128 ⊕ Fin 41 → ZMod 2)) {d : ℕ}
    (hd : Module.finrank (ZMod 2) K + d = 169) (x0 : Fin 128 ⊕ Fin 41 → ZMod 2) :
    (univ.filter fun t : (Fin 128 ⊕ Fin 41 → ZMod 2) × F64 × F64 =>
        t.1 - x0 ∈ K ∧ ¬ Function.Surjective
          ((OutputMap.B blk128 P41 t.2.1 t.2.2).domRestrict K)).card * 2 ^ d * 2 ^ 41 ≤
      (2 ^ d - 1) * 2 ^ 169 * (2 ^ 64) ^ 2 := by
  have h := OutputMap.rank_loss blk128 P41 blk128_injective P41_surjective K hd x0
  rw [card_F64] at h
  exact h

/-! ### (J3) The tweak term -/

theorem card_ker_pi0 : Fintype.card (LinearMap.ker pi0) = 2 ^ 271 := by
  have h := Separation.card_ker pi0 pi0_surjective
  rw [card_label, pow_succ', Fintype.card_eq_nat_card] at h
  rw [Fintype.card_eq_nat_card]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h

set_option linter.constructorNameAsVariable false in
/-- (J3) At most 169 of the `2 ^ 271` even tweaks make some difference vanish. -/
theorem zero_difference_272 (D0 : Fin 169 → Label) :
    (univ.filter fun Γ : LinearMap.ker pi0 => ∃ i, D0 i + (Γ : Label) = 0).card ≤ 169 := by
  calc _ = ((univ.filter fun Γ : LinearMap.ker pi0 => ∃ i, D0 i + (Γ : Label) = 0).map
        (Function.Embedding.subtype _)).card := (card_map _).symm
    _ ≤ (univ.image fun i : Fin 169 => -D0 i).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hx
        obtain ⟨Γ, ⟨i, hi⟩, rfl⟩ := hx
        exact mem_image.mpr ⟨i, mem_univ _, add_eq_zero_iff_neg_eq.mp hi⟩
    _ ≤ 169 := card_image_le.trans (by simp)

/-! ### (J4) Output rows and check columns over the raw rows -/

/-- Output row `j` of `B = [I | U]`, as a binary vector on the raw rows. -/
noncomputable def Brow (α β : F64) (j : Fin 128) : Fin 169 → ZMod 2 :=
  fun i => OutputMap.Bt blk128 P41 α β (Pi.single j 1) (rows i)

theorem dot_Brow (α β : F64) (j : Fin 128) (x : Fin 169 → ZMod 2) :
    dot (Brow α β j) x = OutputMap.B blk128 P41 α β (x ∘ rows.symm) j := by
  have h := OutputMap.dot_B blk128 P41 α β (Pi.single j 1) (x ∘ rows.symm)
  rw [single_dotProduct, one_mul] at h
  rw [h, dotProduct, dot]
  exact Fintype.sum_equiv rows _ _ fun i => by simp [Brow]

/-- Combining the receiver's labels with output row `j` shifts the zero-branch combination by
the output bit `(B b)_j` times `Δ`. -/
theorem mix_Brow_eff (α β : F64) (j : Fin 128) (r : Fin 169 → Label) (Δ : Label)
    (b : Fin 169 → ZMod 2) :
    mix (Brow α β j) (eff r (fun _ => Δ) b) =
      mix (Brow α β j) r + OutputMap.B blk128 P41 α β (b ∘ rows.symm) j • Δ := by
  rw [mix_eff_const, dot_Brow]

/-- (J4) `Label.honest_output` for output row `j`. -/
theorem honest_output_Brow {Δ : Label} (hΔ : pi0 Δ = 1) (α β : F64) (j : Fin 128)
    (r : Fin 169 → Label) (b : Fin 169 → ZMod 2)
    {y : Label} (hy : y = mix (Brow α β j) (eff r (fun _ => Δ) b)) {σ u : ZMod 2}
    (hu : u = σ + pi0 y) :
    lam pi0 Δ (σ + u) (mix (Brow α β j) r) = y :=
  honest_output pi0 hΔ (Brow α β j) r b hy hu

/-- Combining the receiver's labels with check column `j` shifts the zero-branch combination
by the check bit of the packed choice times `Δ`. -/
theorem mix_col_eff (β : Fin 1989 → F64) (j : Fin 1989) (r : Fin 169 → Label) (Δ : Label)
    (b : Fin 169 → ZMod 2) :
    mix (Separation.col pack169 point β j) (eff r (fun _ => Δ) b) =
      mix (Separation.col pack169 point β j) r +
        CheckCode.checkBit (β j) (point j) (pack169 b) • Δ := by
  rw [mix_eff_const, Separation.dot_col]

/-- (J4) `Label.honest_check` for check column `j`. -/
theorem honest_check_col {Δ : Label} (hΔ : pi0 Δ = 1) (β : Fin 1989 → F64) (j : Fin 1989)
    (r : Fin 169 → Label) (b : Fin 169 → ZMod 2)
    {x : Label} (hx : x = mix (Separation.col pack169 point β j) (eff r (fun _ => Δ) b)) :
    lam pi0 Δ (pi0 x) (mix (Separation.col pack169 point β j) r) = x :=
  honest_check pi0 hΔ (Separation.col pack169 point β j) r b hx

/-! ### (J5) The constant `d_aff` -/

/-- The sender's statistical term `169 · 2⁻²⁷¹ + C(2¹⁶⁹, 2) (7/8)¹⁹⁸⁵ + 2⁻⁴¹`. -/
noncomputable def dAff : ℚ :=
  169 / 2 ^ 271 + (Nat.choose (2 ^ 169) 2 : ℚ) * 7 ^ 1985 / 8 ^ 1985 + 1 / 2 ^ 41

theorem choose_two_pow_169 : Nat.choose (2 ^ 169) 2 = 2 ^ 168 * (2 ^ 169 - 1) := by
  rw [Nat.choose_two_right]
  decide +kernel

theorem dAff_nonneg : 0 ≤ dAff := by
  unfold dAff; positivity

theorem dAff_le_nat :
    ((169 * 8 ^ 1985 + 2 ^ 271 * (2 ^ 168 * (2 ^ 169 - 1) * 7 ^ 1985)) * 2 ^ 41 +
        2 ^ 271 * 8 ^ 1985 * 1) * (10000 * 2 ^ 41) ≤
      10474 * (2 ^ 271 * 8 ^ 1985 * 2 ^ 41) := by
  decide +kernel

theorem dAff_le : dAff ≤ (10474 / 10000) / 2 ^ 41 := by
  unfold dAff
  rw [choose_two_pow_169, div_add_div _ _ (by positivity) (by positivity),
    div_add_div _ _ (by positivity) (by positivity), div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast dAff_le_nat

theorem ratio_pow : ((10474 : ℚ) / 10000) ^ 1000 < 2 ^ 67 := by
  rw [div_pow, div_lt_iff₀ (by positivity)]
  have h : (10474 : ℕ) ^ 1000 < 2 ^ 67 * 10000 ^ 1000 := by decide +kernel
  exact_mod_cast h

/-- (J5) `d_aff < 2^(-40.933)`, as `d_aff ^ 1000 < 2 ^ (-40933)`. -/
theorem dAff_pow : dAff ^ 1000 < 1 / 2 ^ 40933 := by
  calc dAff ^ 1000 ≤ ((10474 / 10000) / 2 ^ 41) ^ 1000 :=
        pow_le_pow_left₀ dAff_nonneg dAff_le 1000
    _ = (10474 / 10000) ^ 1000 / 2 ^ 41000 := by rw [div_pow, ← pow_mul]
    _ < 2 ^ 67 / 2 ^ 41000 := div_lt_div_of_pos_right ratio_pow (by positivity)
    _ = 1 / 2 ^ 40933 := by
        rw [show (2 : ℚ) ^ 41000 = 2 ^ 67 * 2 ^ 40933 by rw [← pow_add],
          div_mul_cancel_left₀ (by positivity), one_div]

/-! ### (J6) The three probabilities -/

/-- Over a uniform even tweak `Γ`, the probability that some `D0 i + Γ` vanishes. -/
noncomputable def probZero (D0 : Fin 169 → Label) : ℚ :=
  ((univ.filter fun Γ : LinearMap.ker pi0 => ∃ i, D0 i + (Γ : Label) = 0).card : ℚ) /
    Fintype.card (LinearMap.ker pi0)

/-- Over fresh check coins, the probability that some pair needing separation is not
separated. -/
noncomputable def probSep (c0 D : Fin 169 → Label) : ℚ :=
  ((badCoins c0 D).card : ℚ) / Fintype.card (Separation.Coins F64 Label 1989)

/-- Over a uniform raw choice and fresh `α, β`, the probability that the choice lies in
`x0 + K` and `B` is not surjective on `K`. -/
noncomputable def probRank (K : Submodule (ZMod 2) (Fin 128 ⊕ Fin 41 → ZMod 2))
    (x0 : Fin 128 ⊕ Fin 41 → ZMod 2) : ℚ :=
  ((univ.filter fun t : (Fin 128 ⊕ Fin 41 → ZMod 2) × F64 × F64 =>
      t.1 - x0 ∈ K ∧ ¬ Function.Surjective
        ((OutputMap.B blk128 P41 t.2.1 t.2.2).domRestrict K)).card : ℚ) /
    Fintype.card ((Fin 128 ⊕ Fin 41 → ZMod 2) × F64 × F64)

theorem probZero_le (D0 : Fin 169 → Label) : probZero D0 ≤ 169 / 2 ^ 271 := by
  unfold probZero
  rw [card_ker_pi0, Nat.cast_pow, Nat.cast_ofNat,
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast zero_difference_272 D0

theorem probSep_le (c0 D : Fin 169 → Label) :
    probSep c0 D ≤ (Nat.choose (2 ^ 169) 2 : ℚ) * 7 ^ 1985 / 8 ^ 1985 := by
  unfold probSep
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
  have h := (Nat.cast_le (α := ℚ)).2 (separation_169 c0 D)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_ofNat] at h
  exact h

theorem card_rank_space :
    Fintype.card ((Fin 128 ⊕ Fin 41 → ZMod 2) × F64 × F64) = 2 ^ 169 * (2 ^ 64) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, card_F64, Fintype.card_fun, Fintype.card_sum,
    ZMod.card, Fintype.card_fin, Fintype.card_fin, sq]

theorem probRank_le (K : Submodule (ZMod 2) (Fin 128 ⊕ Fin 41 → ZMod 2)) {d : ℕ}
    (hd : Module.finrank (ZMod 2) K + d = 169) (x0 : Fin 128 ⊕ Fin 41 → ZMod 2) :
    probRank K x0 ≤ ((2 : ℚ) ^ d - 1) / 2 ^ d / 2 ^ 41 := by
  have h := rank_loss_128 K hd x0
  set c := (univ.filter fun t : (Fin 128 ⊕ Fin 41 → ZMod 2) × F64 × F64 =>
      t.1 - x0 ∈ K ∧ ¬ Function.Surjective
        ((OutputMap.B blk128 P41 t.2.1 t.2.2).domRestrict K)).card
  have hq : (c : ℚ) * 2 ^ d * 2 ^ 41 ≤ ((2 : ℚ) ^ d - 1) * 2 ^ 169 * (2 ^ 64) ^ 2 := by
    have h' := (Nat.cast_le (α := ℚ)).2 h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h'
    exact h'
  unfold probRank
  rw [card_rank_space, div_div, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination hq

theorem rank_term_le (d : ℕ) : ((2 : ℚ) ^ d - 1) / 2 ^ d / 2 ^ 41 ≤ 1 / 2 ^ 41 := by
  rw [div_le_div_iff_of_pos_right (by positivity), div_le_one (by positivity)]
  linarith

/-- The three right-hand sides add up to at most `d_aff`. -/
theorem rhs_sum_le (d : ℕ) :
    169 / 2 ^ 271 + (Nat.choose (2 ^ 169) 2 : ℚ) * 7 ^ 1985 / 8 ^ 1985 +
      ((2 : ℚ) ^ d - 1) / 2 ^ d / 2 ^ 41 ≤ dAff := by
  unfold dAff
  exact add_le_add le_rfl (rank_term_le d)

/-- (J6) The sender's statistical term: the three failure probabilities, each over its own
probability space, add up to at most `d_aff`. -/
theorem sender_statistical_term (D0 c0 D : Fin 169 → Label)
    (K : Submodule (ZMod 2) (Fin 128 ⊕ Fin 41 → ZMod 2)) {d : ℕ}
    (hd : Module.finrank (ZMod 2) K + d = 169) (x0 : Fin 128 ⊕ Fin 41 → ZMod 2) :
    probZero D0 + probSep c0 D + probRank K x0 ≤ dAff :=
  le_trans (add_le_add (add_le_add (probZero_le D0) (probSep_le c0 D)) (probRank_le K hd x0))
    (rhs_sum_le d)

end QromOT.BatchOT.Profile
