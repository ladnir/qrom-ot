module

public import QromOT.Concrete.Decoding.Formula

/-!
# The decoding failure bound from the pair bound

`decBound_of_pairBound`: for every `t > 0`, the pair moment bound `PairBound t` implies
`Instance.DecBound (decFormula t)`. The argument is a union bound over the 169 rows, the
contrapositive of `Instance.dec_encrypt` (decoding fails only if two coordinates `k < l` have
unscaled noise of size at least `q/4`), a union over the `C(281, 2)` pairs `k < l` and the four sign
pairs, and Chernoff's bound `1_{x ≥ a} ≤ exp (t (x - a))`.

The bulk of the file is the averaging plumbing, kept generic: `averagePi` of a function of one
coordinate is the average of one draw (`averagePi_eval`), the uniform expectation over `ι → X` of a
function of one coordinate is the expectation over `X` (`expect_pi_eval`), and the two offsets
`D₀, D₁` marginalize to one (`expect_expect_ite`). `expect_rows_le` packages the union over rows
with the marginalization of the other rows.

## Main results

* `expect_rows_le`: a union bound over rows, for any index type and laws.
* `one_le_chernoffSum_of_dec_ne`: on a decryption failure of one row, the Chernoff sum over pairs
  and signs is at least `1`.
* `row_le`: the average of the Chernoff sum of one row is at most
  `4 · C(281, 2) · exp (-(t q / 2)) · pairMgf t`, given `PairBound t`.
* `decBound_of_pairBound`: `PairBound t → DecBound (decFormula t)` for `t > 0`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset Cslib Cslib.Probability.PMF
open QromOT.BatchOT.Ring512 (q R)
open QromOT.BatchOT.Instance
open scoped BigOperators

/-! ### Averages: generic plumbing -/

section Plumbing

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The weights of a probability mass function on a finite type sum to `1`. -/
theorem sum_toReal_eq_one (law : PMF X) : ∑ y, (law y).toReal = 1 := by
  simpa [average] using average_const law 1

/-- `averagePi` is monotone. -/
theorem averagePi_mono (law : PMF X) {f g : (ι → X) → ℝ} (h : ∀ x, f x ≤ g x) :
    averagePi law f ≤ averagePi law g :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- `averagePi` commutes with finite sums. -/
theorem averagePi_finsetSum {κ : Type} (law : PMF X) (s : Finset κ) (f : κ → (ι → X) → ℝ) :
    averagePi law (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, averagePi law (f j) := by
  simp only [averagePi, Finset.mul_sum]
  exact Finset.sum_comm

/-- `average` commutes with finite sums. -/
theorem average_finsetSum {κ : Type} (law : PMF X) (s : Finset κ) (f : κ → X → ℝ) :
    average law (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, average law (f j) := by
  simp only [average, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Marginalizing independent draws.** Averaging a function of coordinate `i` over independent
draws at every index is averaging it over one draw. -/
theorem averagePi_eval (law : PMF X) (i : ι) (f : X → ℝ) :
    averagePi law (fun x => f (x i)) = average law f := by
  calc averagePi law (fun x => f (x i))
      = ∑ x : ι → X, ∏ j, ((law (x j)).toReal * if j = i then f (x j) else 1) := by
        unfold averagePi
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i, ite_eq_left (mem_univ i)]
    _ = ∏ j, ∑ y, ((law y).toReal * if j = i then f y else 1) :=
        (Fintype.prod_sum fun j y => (law y).toReal * if j = i then f y else 1).symm
    _ = ∏ j, if j = i then average law f else 1 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs
        · rfl
        · simp only [mul_one, sum_toReal_eq_one]
    _ = average law f := by rw [Finset.prod_ite_eq' univ i, ite_eq_left (mem_univ i)]

/-- The uniform expectation over `ι → X` is `averagePi` of the uniform law on `X`. -/
theorem expect_eq_averagePi [Nonempty X] (g : (ι → X) → ℝ) :
    𝔼 A, g A = averagePi (uniformOfFintype X) g := by
  simp only [averagePi, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.prod_const, Finset.card_univ, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Nat.cast_pow, div_eq_inv_mul, Finset.mul_sum, inv_pow]

/-- **Marginalizing a uniform vector.** The uniform expectation over `A : ι → X` of a function of
`A i` is the uniform expectation over `X`. -/
theorem expect_pi_eval [Nonempty X] (i : ι) (f : X → ℝ) :
    𝔼 A : ι → X, f (A i) = 𝔼 a, f a := by
  rw [expect_eq_averagePi, averagePi_eval, average_uniform]

end Plumbing

/-- **The selected offset.** For uniform independent `D₀, D₁`, the selected one
`if p then D₀ else D₁` is uniform. -/
theorem expect_expect_ite {O : Type} [Fintype O] [Nonempty O] (p : Prop) [Decidable p]
    (f : O → ℝ) :
    𝔼 D₀ : O, 𝔼 D₁ : O, f (if p then D₀ else D₁) = 𝔼 D, f D := by
  by_cases hp : p
  · simp only [ite_eq_left hp, Fintype.expect_const]
  · simp only [ite_eq_right hp, Fintype.expect_const]

/-- **The union bound over rows.** Let `g` (the failure indicator of the whole batch) be bounded
pointwise by a sum over rows `i` of `F i`, evaluated at the row's setup `A i`, the shared value
`DU`, the row's selected offset `off D₀ D₁ i` and the row's coins. If the average of each `F i` is
at most `C` for every setup, the average of `g` is at most `|ι| · C`. The other rows are
marginalized out with `averagePi_eval` and `expect_pi_eval`; `hoff` says the selected offset is
uniform. -/
theorem expect_rows_le {ι X Y O K E : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    [Fintype Y] [Fintype O] [Fintype K] [Fintype E] (kl : PMF K) (el : PMF E)
    (off : O → O → ι → O)
    (hoff : ∀ (i : ι) (f : O → ℝ), 𝔼 D₀ : O, 𝔼 D₁ : O, f (off D₀ D₁ i) = 𝔼 D, f D)
    (g : (ι → X) → Y → O → O → (ι → K) → (ι → E) → ℝ) (F : ι → X → Y → O → K → E → ℝ)
    (hg : ∀ A DU D₀ D₁ kc ec,
      g A DU D₀ D₁ kc ec ≤ ∑ i, F i (A i) DU (off D₀ D₁ i) (kc i) (ec i))
    (C : ℝ) (hC : ∀ i a, 𝔼 DU : Y, 𝔼 D : O,
      average kl (fun k => average el (fun e => F i a DU D k e)) ≤ C) :
    𝔼 A : ι → X, 𝔼 DU : Y, 𝔼 D₀ : O, 𝔼 D₁ : O,
      averagePi kl (fun kc => averagePi el (fun ec => g A DU D₀ D₁ kc ec)) ≤
        Fintype.card ι * C := by
  calc _ ≤ 𝔼 A : ι → X, 𝔼 DU : Y, 𝔼 D₀ : O, 𝔼 D₁ : O, averagePi kl (fun kc => averagePi el
          (fun ec => ∑ i, F i (A i) DU (off D₀ D₁ i) (kc i) (ec i))) :=
        Finset.expect_le_expect fun A _ => Finset.expect_le_expect fun DU _ =>
          Finset.expect_le_expect fun D₀ _ => Finset.expect_le_expect fun D₁ _ =>
            averagePi_mono kl fun kc => averagePi_mono el fun ec => hg A DU D₀ D₁ kc ec
    _ = ∑ i, 𝔼 A : ι → X, 𝔼 DU : Y, 𝔼 D₀ : O, 𝔼 D₁ : O, averagePi kl (fun kc => averagePi el
          (fun ec => F i (A i) DU (off D₀ D₁ i) (kc i) (ec i))) := by
        simp only [averagePi_finsetSum, Finset.expect_sum_comm]
    _ = ∑ i, 𝔼 a : X, 𝔼 DU : Y, 𝔼 D : O,
          average kl (fun k => average el (fun e => F i a DU D k e)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have e1 : ∀ (A : ι → X) DU D₀ D₁,
            averagePi kl (fun kc => averagePi el
              (fun ec => F i (A i) DU (off D₀ D₁ i) (kc i) (ec i))) =
            average kl (fun k => average el (fun e => F i (A i) DU (off D₀ D₁ i) k e)) := by
          intro A DU D₀ D₁
          calc _ = averagePi kl (fun kc => average el
                  (fun e => F i (A i) DU (off D₀ D₁ i) (kc i) e)) := by
                congr 1
                funext kc
                exact averagePi_eval el i (fun e => F i (A i) DU (off D₀ D₁ i) (kc i) e)
            _ = _ := averagePi_eval kl i
                  (fun k => average el (fun e => F i (A i) DU (off D₀ D₁ i) k e))
        have e2 : ∀ (A : ι → X) DU, 𝔼 D₀ : O, 𝔼 D₁ : O,
            average kl (fun k => average el (fun e => F i (A i) DU (off D₀ D₁ i) k e)) =
            𝔼 D : O, average kl (fun k => average el (fun e => F i (A i) DU D k e)) :=
          fun A DU => hoff i (fun D => average kl (fun k => average el
              (fun e => F i (A i) DU D k e)))
        simp only [e1, e2]
        exact expect_pi_eval i
          (fun a => 𝔼 DU : Y, 𝔼 D : O, average kl (fun k => average el (fun e => F i a DU D k e)))
    _ ≤ ∑ _i : ι, C :=
        Finset.sum_le_sum fun i _ => Finset.expect_le univ_nonempty fun a _ => hC i a
    _ = Fintype.card ι * C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### One row: pairs, signs and Chernoff -/

/-- The sign `1` or `-1` named by a Boolean. -/
def signOf (s : Bool) : ℝ := if s then 1 else -1

theorem signOf_cases (s : Bool) : signOf s = 1 ∨ signOf s = -1 := by
  cases s <;> simp [signOf]

/-- The sign of `x` times `x` is `|x|`. -/
theorem signOf_mul_self (x : ℝ) : signOf (decide (0 ≤ x)) * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [signOf, h, abs_of_nonneg h]
  · simp [signOf, h, abs_of_neg (lt_of_not_ge h)]

/-- The Chernoff sum of one row: over pairs `k < l` of coordinates and signs `σ₁, σ₂`, the terms
`exp (-(t q / 2)) · exp (t (σ₁ n_k + σ₂ n_l))` with `n = rowNoise A DU D kc ec a`. -/
def chernoffSum (t : ℝ) (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (D : Fin 281 → ZMod q)
    (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2) : ℝ :=
  ∑ l : Fin 281, ∑ k ∈ Iio l, ∑ s₁ : Bool, ∑ s₂ : Bool,
    Real.exp (-(t * q / 2)) *
      Real.exp (t * (signOf s₁ * rowNoise A DU D kc ec a k + signOf s₂ * rowNoise A DU D kc ec a l))

theorem chernoffSum_nonneg (t : ℝ) (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R)
    (D : Fin 281 → ZMod q) (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2) :
    0 ≤ chernoffSum t A DU D kc ec a := by
  unfold chernoffSum
  simp only [Fintype.sum_bool]; positivity

/-- **Chernoff for one pair.** If `|x|, |y| ≥ q/4` and `t ≥ 0`, the term with the signs of `x` and
`y` is at least `1`. -/
theorem one_le_term {t : ℝ} (ht : 0 ≤ t) {x y : ℝ} (hx : (q : ℝ) / 4 ≤ |x|)
    (hy : (q : ℝ) / 4 ≤ |y|) :
    1 ≤ Real.exp (-(t * q / 2)) *
      Real.exp (t * (signOf (decide (0 ≤ x)) * x + signOf (decide (0 ≤ y)) * y)) := by
  rw [signOf_mul_self, signOf_mul_self, ← Real.exp_add]
  apply Real.one_le_exp
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) ht]

/-- If two coordinates `k < l` have unscaled noise of size at least `q/4`, the Chernoff sum is at
least `1`. -/
theorem one_le_chernoffSum_of_pair {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin 3) (Fin 2) R)
    (DU : Fin 2 → R) (D : Fin 281 → ZMod q) (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2)
    {k l : Fin 281} (hkl : k < l) (hk : (q : ℝ) / 4 ≤ |rowNoise A DU D kc ec a k|)
    (hl : (q : ℝ) / 4 ≤ |rowNoise A DU D kc ec a l|) :
    1 ≤ chernoffSum t A DU D kc ec a := by
  refine (one_le_term ht hk hl).trans ?_
  unfold chernoffSum
  refine le_trans ?_ (Finset.single_le_sum
    (fun l' _ => by (simp only [Fintype.sum_bool]; positivity)) (Finset.mem_univ l))
  refine le_trans ?_ (Finset.single_le_sum
    (fun k' _ => by (simp only [Fintype.sum_bool]; positivity)) (Finset.mem_Iio.2 hkl))
  refine le_trans ?_ (Finset.single_le_sum
    (fun s _ => by (simp only [Fintype.sum_bool]; positivity))
    (Finset.mem_univ (decide (0 ≤ rowNoise A DU D kc ec a k))))
  refine le_trans ?_ (Finset.single_le_sum (fun s _ => by positivity)
    (Finset.mem_univ (decide (0 ≤ rowNoise A DU D kc ec a l))))
  exact le_rfl

/-- If at least two coordinates have scaled noise `|noise_k| ≥ 720 q`, the Chernoff sum is at
least `1`. -/
theorem one_le_chernoffSum_of_count {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin 3) (Fin 2) R)
    (DU : Fin 2 → R) (D : Fin 281 → ZMod q) (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2)
    (h : 1 < #{k | 720 * (q : ℤ) ≤
      |RowDecode.noise A DU (secret kc) (ternVec kc.2) D ec.1 ec.2.1 (tailCoins ec a) k|}) :
    1 ≤ chernoffSum t A DU D kc ec a := by
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
  have cvt : ∀ j, 720 * (q : ℤ) ≤
      |RowDecode.noise A DU (secret kc) (ternVec kc.2) D ec.1 ec.2.1 (tailCoins ec a) j| →
      (q : ℝ) / 4 ≤ |rowNoise A DU D kc ec a j| := by
    intro j hj
    have hj' := (Int.cast_le (R := ℝ)).2 hj
    rw [Int.cast_abs, Int.cast_mul, Int.cast_natCast] at hj'
    rw [rowNoise, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2880),
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2880)]
    calc (q : ℝ) / 4 * 2880 = ((720 : ℤ) : ℝ) * q := by push_cast; ring
      _ ≤ _ := hj'
  rcases lt_or_gt_of_ne hkl with h' | h'
  · exact one_le_chernoffSum_of_pair ht A DU D kc ec a h' (cvt k hk) (cvt l hl)
  · exact one_le_chernoffSum_of_pair ht A DU D kc ec a h' (cvt l hl) (cvt k hk)

/-- **One row.** If decryption of branch `a`, with honest key `P a = pubKey A kc` and offset `D a`,
fails, the Chernoff sum of the row is at least `1` (contrapositive of `Instance.dec_encrypt`). -/
theorem one_le_chernoffSum_of_dec_ne {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin 3) (Fin 2) R)
    (DU : Fin 2 → R) (P : ZMod 2 → Fin 3 → R) (μ : ZMod 2 → Label)
    (D : ZMod 2 → Fin 281 → ZMod q) (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2)
    (hP : P a = pubKey A kc)
    (hbad : dec DU (secret kc) (encrypt A DU P μ D ec) a (D a) ≠ μ a) :
    1 ≤ chernoffSum t A DU (D a) kc ec a := by
  apply one_le_chernoffSum_of_count ht
  by_contra hle
  exact hbad (dec_encrypt A DU (ternVec kc.1) (ternVec kc.2) P μ D ec a hP (not_lt.1 hle))

/-- `∑_{l < n} #{k | k < l} = C(n, 2)`. -/
theorem sum_card_Iio (n : ℕ) : ∑ l : Fin n, ((Iio l).card : ℝ) = (n.choose 2 : ℝ) := by
  simp only [Fin.card_Iio]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id,
    Nat.choose_two_right]

/-- **The average of one row's Chernoff sum.** Given `PairBound t`, for every setup `A` and
branch `a`, the average of `chernoffSum` over uniform `D_U`, `D` and honest coins is at most
`4 · C(281, 2) · exp (-(t q / 2)) · pairMgf t`. -/
theorem row_le {t : ℝ} (h : PairBound t) (A : Matrix (Fin 3) (Fin 2) R) (a : ZMod 2) :
    𝔼 DU : Fin 2 → R, 𝔼 D : Fin 281 → ZMod q,
      average keyLaw (fun kc => average (uniformOfFintype EncCoins)
        (fun ec => chernoffSum t A DU D kc ec a)) ≤
      4 * (Nat.choose 281 2 : ℝ) * (Real.exp (-(t * q / 2)) * pairMgf t) := by
  simp only [chernoffSum, average_finsetSum, average_const_mul, Finset.expect_sum_comm,
    ← Finset.mul_expect]
  calc _ ≤ ∑ l : Fin 281, ∑ k ∈ Iio l, ∑ s₁ : Bool, ∑ s₂ : Bool,
        Real.exp (-(t * q / 2)) * pairMgf t := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => ?_
        exact mul_le_mul_of_nonneg_left
          (h A a k l (ne_of_lt (Finset.mem_Iio.1 hk)) _ _ (signOf_cases s₁) (signOf_cases s₂))
          (Real.exp_pos _).le
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
          ← Finset.sum_mul, sum_card_Iio]
        push_cast
        ring

/-! ### The decoding failure bound -/

/-- **The decoding failure bound from the pair bound.** -/
theorem decBound_of_pairBound {t : ℝ} (ht : 0 < t) (h : PairBound t) :
    Instance.DecBound (decFormula t) := by
  intro b μ other
  have : Nonempty batch169.RowPub := ⟨(0 : Matrix (Fin 3) (Fin 2) R)⟩
  have : Nonempty batch169.Offset := ⟨(0 : Fin 281 → ZMod q)⟩
  calc _ ≤ (Fintype.card batch169.Row : ℝ) *
        (4 * (Nat.choose 281 2 : ℝ) * (Real.exp (-(t * q / 2)) * pairMgf t)) :=
        expect_rows_le (ι := batch169.Row) (X := batch169.RowPub) (Y := batch169.SharedPub)
          (O := batch169.Offset) batch169.keyLaw batch169.encLaw
          (fun D₀ D₁ i => batch169.offset D₀ D₁ (b i))
          (fun i f => expect_expect_ite (b i = 0) f) _
          (fun i a DU D kc ec => chernoffSum t a DU D kc ec (b i)) ?_ _
          (fun i a => row_le h a (b i))
    _ = decFormula t := by
        rw [card_row, decFormula]
        push_cast
        ring
  intro A DU D₀ D₁ kc ec
  split_ifs with hex
  · obtain ⟨i, hi⟩ := hex
    have hP : (fun a => if a = b i then pubKey (A i) (kc i) else other i) (b i) =
        pubKey (A i) (kc i) := ite_eq_left rfl
    have hi' : dec DU (secret (kc i)) (encrypt (A i) DU
        (fun a => if a = b i then pubKey (A i) (kc i) else other i) (μ i)
        (fun a => if a = 0 then D₀ else D₁) (ec i)) (b i)
        (if b i = 0 then D₀ else D₁) ≠ μ i (b i) := hi
    have h1 := one_le_chernoffSum_of_dec_ne ht.le (A i) DU _ (μ i) _ (kc i) (ec i) (b i) hP hi'
    refine le_trans h1 ?_
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => chernoffSum_nonneg _ _ _ _ _ _ _)
      (Finset.mem_univ i))
    exact le_rfl
  · exact Finset.sum_nonneg fun j _ => chernoffSum_nonneg _ _ _ _ _ _ _

end QromOT.BatchOT.DecBound
