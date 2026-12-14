module

public import QromOT.Concrete.Decoding.Rounding
public import QromOT.Concrete.Decoding.Bilinear

/-!
# The decoding failure bound: the pair moment bound

For one row, branch `a`, distinct coordinates `k ≠ l` and signs `σ₁, σ₂`, the exponential moment
of `σ₁ n_k + σ₂ n_l`, where `n = rowNoise` is the unscaled noise
`[eᵀy]_k + E_V,k / 8 − [sᵀ E_H]_k / 360`, is at most `pairMgf t` (scope §2).

The proof unfolds the noise over `ℝ` (`rowNoise_eq`), splits the exponential into a tape factor
in `(e, y)`, a tail factor in the tail rounding errors and a head factor in `(s, E_H)`
(`exp_rowNoise`), moves the offset averages inside (`average_swap`), and translates the offsets
`D_U ↦ Aᵀy + D_U`, `D ↦ [Pᵀy]₂₈₁ + D` (`average_headErr`, `average_tailErr`), after which the
setup `A` and the key `P` are gone. The key and encryption laws split into coordinates
(`average_outer_factor`), and each factor is bounded: the tape and head factors by
`bilinear_mgf_le`, the tail factor by independence of two coordinates and `rerr_mgf_le`.

## Main results

* `pairBound` **(the pair moment bound)**: `PairBound t` for every `t > 0`.

The helper definitions and lemmas live in the namespace `QromOT.BatchOT.DecBound.Noise`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

namespace Noise

open Finset Cslib Cslib.Probability.PMF
open QromOT.BatchOT.Ring512 (q R)
open QromOT.BatchOT.Instance
open scoped BigOperators

/-! ### Finite averages -/

/-- The uniform average is the sum with weight `1 / card`. -/
theorem average_uniform_eq {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    average (uniformOfFintype X) f = ∑ x, ((Fintype.card X : ℕ) : ℝ)⁻¹ * f x := by
  simp only [average, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The uniform weights sum to one. -/
theorem sum_inv_card (X : Type) [Fintype X] [Nonempty X] :
    ∑ _x : X, ((Fintype.card X : ℕ) : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- An average of a nonnegative function is nonnegative. -/
theorem average_nonneg {X : Type} [Fintype X] (p : PMF X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ average p f :=
  sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (h x)

/-- A constant factor on the right comes out of an average. -/
theorem average_mul_const {X : Type} [Fintype X] (p : PMF X) (f : X → ℝ) (c : ℝ) :
    average p (fun x => f x * c) = average p f * c := by
  simp only [average, sum_mul, mul_assoc]

/-- The uniform average is invariant under a bijection. -/
theorem average_uniform_equiv {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ) (h : ∀ x, f x = g (e x)) :
    average (uniformOfFintype X) f = average (uniformOfFintype Y) g := by
  rw [average_uniform_eq, average_uniform_eq, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ fun x => by rw [h]

/-- The uniform law on a product is the product of the uniform laws. -/
theorem average_uniform_prod {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (f : X × Y → ℝ) :
    average (uniformOfFintype (X × Y)) f =
      average (uniformOfFintype X) fun x => average (uniformOfFintype Y) fun y => f (x, y) := by
  simp only [average_uniform_eq, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    mul_sum, mul_assoc]

/-- Four averages commute pairwise: the first two move inside the last two. -/
theorem average_swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (pa : PMF A) (pb : PMF B) (pc : PMF C) (pd : PMF D) (f : A → B → C → D → ℝ) :
    (average pa fun a => average pb fun b => average pc fun c => average pd fun d => f a b c d) =
      average pc fun c => average pd fun d => average pa fun a => average pb fun b =>
        f a b c d := by
  calc (average pa fun a => average pb fun b => average pc fun c => average pd fun d => f a b c d)
      = average pa fun a => average pc fun c => average pb fun b => average pd fun d =>
          f a b c d := by
        congr 1; funext a; exact average_comm _ _ _
    _ = average pa fun a => average pc fun c => average pd fun d => average pb fun b =>
          f a b c d := by
        congr 1; funext a; congr 1; funext c; exact average_comm _ _ _
    _ = average pc fun c => average pa fun a => average pd fun d => average pb fun b =>
          f a b c d := average_comm _ _ _
    _ = _ := by
        congr 1; funext c; exact average_comm _ _ _

/-- A product of a constant, a function of the inner variable and a function of the outer
variable averages to the product of the averages. -/
theorem average_factor {X Y : Type} [Fintype X] [Fintype Y] (p : PMF X) (p' : PMF Y) (a : ℝ)
    (T : Y → ℝ) (H : X → ℝ) :
    (average p fun x => average p' fun y => a * T y * H x) =
      a * average p' T * average p H := by
  have h1 : ∀ x, (average p' fun y => a * T y * H x) = a * average p' T * H x := fun x => by
    rw [average_mul_const p' (fun y => a * T y) (H x), average_const_mul p' T a]
  simp only [h1]
  exact average_const_mul p H _

/-- **Two coordinates of a uniform vector are independent**: for `k ≠ l`, a product of a function
of coordinate `k` and a function of coordinate `l` averages to the product of their averages. -/
theorem average_two_coord {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {k l : ι} (hkl : k ≠ l) (f g : X → ℝ) :
    (average (uniformOfFintype (ι → X)) fun x => f (x k) * g (x l)) =
      average (uniformOfFintype X) f * average (uniformOfFintype X) g := by
  let h : ι → X → ℝ := fun i a => if i = k then f a else if i = l then g a else 1
  have hprod : ∀ x : ι → X, ∏ i, h i (x i) = f (x k) * g (x l) := by
    intro x
    rw [Finset.prod_eq_mul k l hkl (fun c _ hc => by simp only [h, hc.1, hc.2, ↓reduceIte])
      (fun hk => absurd (mem_univ k) hk) (fun hl => absurd (mem_univ l) hl)]
    simp only [h, hkl.symm, ↓reduceIte]
  have hfac : ∏ i, ∑ a, ((Fintype.card X : ℕ) : ℝ)⁻¹ * h i a =
      (∑ a, ((Fintype.card X : ℕ) : ℝ)⁻¹ * f a) * ∑ a, ((Fintype.card X : ℕ) : ℝ)⁻¹ * g a := by
    rw [Finset.prod_eq_mul k l hkl (fun c _ hc => by
        simp only [h, hc.1, hc.2, ↓reduceIte, mul_one]
        exact sum_inv_card X)
      (fun hk => absurd (mem_univ k) hk) (fun hl => absurd (mem_univ l) hl)]
    simp only [h, hkl.symm, ↓reduceIte]
  simp only [average_uniform_eq]
  rw [← hfac, ← sum_pi_prod]
  refine sum_congr rfl fun x _ => ?_
  rw [hprod, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]

/-- The uniform average over `ι → κ → X` as a sum with product weights. -/
theorem average_uniform_pi2 {ι κ X : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype X] [Nonempty X] (g : (ι → κ → X) → ℝ) :
    average (uniformOfFintype (ι → κ → X)) g =
      ∑ y, (∏ _i : ι, ∏ _j : κ, ((Fintype.card X : ℕ) : ℝ)⁻¹) * g y := by
  rw [average_uniform_eq]
  refine sum_congr rfl fun y _ => ?_
  simp only [prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow, ← pow_mul]

/-- The `CBD₁` key coins as a sum with product weights. -/
theorem average_ternPi (c : ℕ) (f : (Fin c → Fin 512 → Fin 3) → ℝ) :
    average (ternPi c) f = ∑ m, (∏ i, ∏ j, (tern (m i j)).toReal) * f m := by
  simp only [average, ternPi, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- The `CBD₁` key coins averaged against uniform inputs, as the sum in `bilinear_mgf_le`. -/
theorem average_ternPi_uniform {c : ℕ} {X : Type} [Fintype X] [Nonempty X]
    (E : (Fin c → Fin 512 → Fin 3) → (Fin c → Fin 512 → X) → ℝ) :
    (average (ternPi c) fun m =>
        average (uniformOfFintype (Fin c → Fin 512 → X)) fun y => E m y) =
      ∑ m, ∑ y, ((∏ i, ∏ j, (tern (m i j)).toReal) *
        ∏ _i : Fin c, ∏ _j : Fin 512, ((Fintype.card X : ℕ) : ℝ)⁻¹) * E m y := by
  rw [average_ternPi]
  refine sum_congr rfl fun m _ => ?_
  rw [average_uniform_pi2, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- Merging two uniform arrays into one uniform array of pairs. -/
theorem average_merge {ι κ X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (G : (ι → κ → X) → (ι → κ → Y) → ℝ) :
    (average (uniformOfFintype (ι → κ → Y)) fun c =>
        average (uniformOfFintype (ι → κ → X)) fun z => G z c) =
      average (uniformOfFintype (ι → κ → X × Y)) fun w =>
        G (fun i j => (w i j).1) (fun i j => (w i j).2) := by
  refine (average_uniform_prod (fun p : (ι → κ → Y) × (ι → κ → X) => G p.2 p.1)).symm.trans ?_
  refine (average_uniform_equiv
    ⟨fun w => (fun i j => (w i j).2, fun i j => (w i j).1), fun p i j => (p.2 i j, p.1 i j),
      fun _ => rfl, fun _ => rfl⟩
    (fun w => G (fun i j => (w i j).1) (fun i j => (w i j).2))
    (fun p : (ι → κ → Y) × (ι → κ → X) => G p.2 p.1) fun _ => rfl).symm

/-! ### The noise over `ℝ` -/

/-- Dividing the second argument of `innerPoly` by a constant divides the result. -/
theorem innerPoly_div_const {m n : ℕ} (b r : Fin m → Fin n → ℝ) (c : ℝ) (i : Fin n) :
    innerPoly b (fun l j => r l j / c) i = innerPoly b r i / c := by
  have h := RowDecode.innerPoly_lin b r r c⁻¹ 0 i
  simp only [zero_mul, add_zero] at h
  simp only [div_eq_inv_mul]
  exact h

/-- The signed lift of a `CBD₁` vector: coefficient index `m` names `m - 1`. -/
theorem liftR_ternVec_real {c : ℕ} (m : Fin c → Fin 512 → Fin 3) (i : Fin c) (j : Fin 512) :
    ((RowDecode.liftR (ternVec m) i j : ℤ) : ℝ) = ((m i j : ℕ) : ℝ) - 1 := by
  have h : RowDecode.liftR (ternVec m) i j = (ternVal (m i j)).valMinAbs := rfl
  rw [h, valMinAbs_ternVal]
  norm_num

/-- The tape coefficients over `ℝ`. -/
theorem tapeZ_real (y : RowCipher.Tape) (i : Fin 3) (j : Fin 512) :
    ((RowCipher.tapeZ y i j : ℤ) : ℝ) = ((y i j : ℕ) : ℝ) - 66 := by
  simp [RowCipher.tapeZ]

/-- **The unscaled noise over `ℝ`**: `n_k = [eᵀy]_k + E_V,k / 8 − [sᵀ (E_H / 360)]_k`, with the
`CBD₁` coefficients `m - 1` and the tape coefficients `v - 66`. -/
theorem rowNoise_eq (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (D : Fin 281 → ZMod q)
    (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2) (k : Fin 281) :
    rowNoise A DU D kc ec a k =
      innerPoly (fun i j => ((kc.2 i j : ℕ) : ℝ) - 1) (fun i j => ((ec.1 i j : ℕ) : ℝ) - 66)
          (RowDecode.idx k) +
        (RowDecode.tailErr (A.mulVec (secret kc) + ternVec kc.2) D ec.1 (tailCoins ec a) k :
          ℝ) / 8 -
        innerPoly (fun i j => ((kc.1 i j : ℕ) : ℝ) - 1)
          (fun i j => (RowDecode.headErr A DU ec.1 ec.2.1 i j : ℝ) / 360) (RowDecode.idx k) := by
  rw [innerPoly_div_const]
  simp only [rowNoise, RowDecode.noise, secret]
  push_cast
  rw [RowDecode.intCast_innerPoly, RowDecode.intCast_innerPoly]
  simp only [liftR_ternVec_real, tapeZ_real]
  ring

/-- The tape factor `exp(t (σ₁ [eᵀy]_k + σ₂ [eᵀy]_l))`. -/
def tapeExp (t σ₁ σ₂ : ℝ) (k l : Fin 281) (e : Fin 3 → Fin 512 → Fin 3) (y : RowCipher.Tape) :
    ℝ :=
  Real.exp (t * (σ₁ * innerPoly (fun i j => ((e i j : ℕ) : ℝ) - 1)
      (fun i j => ((y i j : ℕ) : ℝ) - 66) (RowDecode.idx k) +
    σ₂ * innerPoly (fun i j => ((e i j : ℕ) : ℝ) - 1)
      (fun i j => ((y i j : ℕ) : ℝ) - 66) (RowDecode.idx l)))

/-- The tail factor `exp(t σ₁ E_k / 8) · exp(t σ₂ E_l / 8)` of tail rounding errors `E`. -/
def tailExp (t σ₁ σ₂ : ℝ) (k l : Fin 281) (E : Fin 281 → ℤ) : ℝ :=
  Real.exp ((t * σ₁) * ((E k : ℝ) / 8)) * Real.exp ((t * σ₂) * ((E l : ℝ) / 8))

/-- The head factor `exp(t (−σ₁ [sᵀ(E/360)]_k − σ₂ [sᵀ(E/360)]_l))` of head rounding errors `E`. -/
def headExp (t σ₁ σ₂ : ℝ) (k l : Fin 281) (s : Fin 2 → Fin 512 → Fin 3)
    (E : Fin 2 → Fin 512 → ℤ) : ℝ :=
  Real.exp (t * (-σ₁ * innerPoly (fun i j => ((s i j : ℕ) : ℝ) - 1)
      (fun i j => (E i j : ℝ) / 360) (RowDecode.idx k) +
    -σ₂ * innerPoly (fun i j => ((s i j : ℕ) : ℝ) - 1)
      (fun i j => (E i j : ℝ) / 360) (RowDecode.idx l)))

/-- The tail factor averaged over uniform tail inputs, for tail coins `J`. -/
def tailAvg (t σ₁ σ₂ : ℝ) (k l : Fin 281) (J : Fin 281 → Fin 8) : ℝ :=
  average (uniformOfFintype (Fin 281 → ZMod q)) fun Z =>
    tailExp t σ₁ σ₂ k l fun i => RowDecode.rerr 8 (Z i) (J i)

/-- The head factor averaged over uniform head inputs, for secret coins `s` and head coins
`cH`. -/
def headAvg (t σ₁ σ₂ : ℝ) (k l : Fin 281) (s : Fin 2 → Fin 512 → Fin 3)
    (cH : Fin 2 → Fin 512 → Fin 360) : ℝ :=
  average (uniformOfFintype (Fin 2 → Fin 512 → ZMod q)) fun Z =>
    headExp t σ₁ σ₂ k l s fun i j => RowDecode.rerr 360 (Z i j) (cH i j)

/-- **Splitting the exponential**: `exp(t(σ₁ n_k + σ₂ n_l))` is the product of the tape, tail and
head factors. -/
theorem exp_rowNoise (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (D : Fin 281 → ZMod q)
    (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2) (k l : Fin 281) (t σ₁ σ₂ : ℝ) :
    Real.exp (t * (σ₁ * rowNoise A DU D kc ec a k + σ₂ * rowNoise A DU D kc ec a l)) =
      tapeExp t σ₁ σ₂ k l kc.2 ec.1 *
        tailExp t σ₁ σ₂ k l
          (RowDecode.tailErr (A.mulVec (secret kc) + ternVec kc.2) D ec.1 (tailCoins ec a)) *
        headExp t σ₁ σ₂ k l kc.1 (RowDecode.headErr A DU ec.1 ec.2.1) := by
  rw [rowNoise_eq, rowNoise_eq]
  simp only [tapeExp, tailExp, headExp, ← Real.exp_add]
  congr 1
  ring

/-! ### Translating the offsets -/

/-- Translation by a fixed vector, as a bijection. -/
def translate {G : Type} [AddCommGroup G] (v : G) : G ≃ G where
  toFun x := v + x
  invFun x := -v + x
  left_inv x := neg_add_cancel_left v x
  right_inv x := add_neg_cancel_left v x

/-- **Translating the head offset**: for fixed `A`, `y`, `cH`, the head inputs `Aᵀy + D_U` are
uniform when `D_U` is, so the head rounding errors average as those of uniform inputs `Z`. -/
theorem average_headErr (A : Matrix (Fin 3) (Fin 2) R) (y : RowCipher.Tape)
    (cH : Fin 2 → Fin 512 → Fin 360) (F : (Fin 2 → Fin 512 → ℤ) → ℝ) :
    (average (uniformOfFintype (Fin 2 → R)) fun DU => F (RowDecode.headErr A DU y cH)) =
      average (uniformOfFintype (Fin 2 → Fin 512 → ZMod q)) fun Z =>
        F fun l j => RowDecode.rerr 360 (Z l j) (cH l j) := by
  refine average_uniform_equiv ((translate (A.transpose.mulVec (RowCipher.tapeR y))).trans
    (Equiv.piCongrRight fun _ => Negacyclic.coeffsEquiv)) _ _ ?_
  intro DU
  rfl

/-- **Translating the tail offset**: for fixed `P`, `y`, `J`, the tail inputs `[Pᵀy]₂₈₁ + D` are
uniform when `D` is, so the tail rounding errors average as those of uniform inputs `Z`. -/
theorem average_tailErr (P : Fin 3 → R) (y : RowCipher.Tape) (J : Fin 281 → Fin 8)
    (F : (Fin 281 → ℤ) → ℝ) :
    (average (uniformOfFintype (Fin 281 → ZMod q)) fun D => F (RowDecode.tailErr P D y J)) =
      average (uniformOfFintype (Fin 281 → ZMod q)) fun Z =>
        F fun k => RowDecode.rerr 8 (Z k) (J k) := by
  refine average_uniform_equiv
    (translate (Ring512.tail (Ring512.inner P (RowCipher.tapeR y)))) _ _ ?_
  intro D
  rfl

/-- **The offsets averaged out**: for fixed key and encryption coins, the average over `D_U` and
`D` is the tape factor times the averaged tail and head factors; `A` no longer appears. -/
theorem average_inner (A : Matrix (Fin 3) (Fin 2) R) (a : ZMod 2) (k l : Fin 281)
    (t σ₁ σ₂ : ℝ) (kc : KeyCoins) (ec : EncCoins) :
    (average (uniformOfFintype (Fin 2 → R)) fun DU =>
      average (uniformOfFintype (Fin 281 → ZMod q)) fun D =>
        Real.exp (t * (σ₁ * rowNoise A DU D kc ec a k + σ₂ * rowNoise A DU D kc ec a l))) =
      tapeExp t σ₁ σ₂ k l kc.2 ec.1 * tailAvg t σ₁ σ₂ k l (tailCoins ec a) *
        headAvg t σ₁ σ₂ k l kc.1 ec.2.1 := by
  simp only [exp_rowNoise]
  rw [average_factor, average_tailErr _ _ _ (tailExp t σ₁ σ₂ k l),
    average_headErr A _ _ (headExp t σ₁ σ₂ k l kc.1)]
  rfl

/-! ### Splitting the key and encryption laws -/

/-- **The coins split into independent parts**: under `keyLaw` and uniform encryption coins, a
product of a function of `(e, y)`, a function of the branch-`a` tail coins and a function of
`(s, cH)` averages to the product of the three averages; the other branch's coins average to
`1`. -/
theorem average_outer_factor (a : ZMod 2) (F : (Fin 3 → Fin 512 → Fin 3) → RowCipher.Tape → ℝ)
    (G : (Fin 281 → Fin 8) → ℝ)
    (H : (Fin 2 → Fin 512 → Fin 3) → (Fin 2 → Fin 512 → Fin 360) → ℝ) :
    (average keyLaw fun kc => average (uniformOfFintype EncCoins) fun ec =>
        F kc.2 ec.1 * G (tailCoins ec a) * H kc.1 ec.2.1) =
      (average (ternPi 3) fun e => average (uniformOfFintype RowCipher.Tape) fun y => F e y) *
        average (uniformOfFintype (Fin 281 → Fin 8)) G *
          average (ternPi 2) fun s =>
            average (uniformOfFintype (Fin 2 → Fin 512 → Fin 360)) fun cH => H s cH := by
  rw [keyLaw, average_bind]
  simp only [average_map, average_uniform_prod]
  by_cases ha : a = 0
  · simp only [tailCoins, ite_eq_left ha, average_const, average_mul_const, average_const_mul]
  · simp only [tailCoins, ite_eq_right ha, average_const, average_mul_const, average_const_mul]

/-! ### The three factors -/

/-- `k ≠ l` gives distinct coefficient indices. -/
theorem idx_ne {k l : Fin 281} (hkl : k ≠ l) : RowDecode.idx k ≠ RowDecode.idx l := fun h =>
  hkl (Fin.ext (by simpa [RowDecode.idx] using congrArg Fin.val h))

/-- A sign stays a sign under negation. -/
theorem neg_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by
  rcases h with rfl | rfl <;> norm_num

/-- The tape coefficient under the uniform weight: moment generating function at most `gy |s|`. -/
theorem tape_hg (s : ℝ) :
    ∑ v : Fin 133, ((Fintype.card (Fin 133) : ℕ) : ℝ)⁻¹ * Real.exp (s * (((v : ℕ) : ℝ) - 66)) ≤
      gy |s| := by
  have h := tape_mgf_le s
  rw [← mul_sum, Fintype.card_fin, inv_mul_eq_div, Nat.cast_ofNat]
  exact h

/-- The head rounding error `rerr 360 z j / 360` for uniform `(z, j)`: moment generating function
at most `gM 360 |s|`. -/
theorem head_hg (s : ℝ) :
    ∑ x : ZMod q × Fin 360, ((Fintype.card (ZMod q × Fin 360) : ℕ) : ℝ)⁻¹ *
      Real.exp (s * ((RowDecode.rerr 360 x.1 x.2 : ℝ) / 360)) ≤ gM 360 |s| := by
  have : NeZero (360 : ℕ) := ⟨by norm_num⟩
  have h := rerr_mgf_le 360 coprime_360 ⟨180, rfl⟩ s
  refine le_of_eq_of_le ?_ h
  rw [← mul_sum, Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Fintype.card_fin,
    inv_mul_eq_div, Nat.cast_mul]
  simp only [Nat.cast_ofNat]

/-- **The tape factor** (`bilinear_mgf_le` with `c = 3`, inputs uniform on `{-66, …, 66}`): at
most `jsq gy t ^ 768`. -/
theorem tape_factor_le {t : ℝ} (ht : 0 < t) {k l : Fin 281} (hkl : k ≠ l) {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    (average (ternPi 3) fun e => average (uniformOfFintype RowCipher.Tape) fun y =>
      tapeExp t σ₁ σ₂ k l e y) ≤ jsq gy t ^ 768 := by
  have hb := @bilinear_mgf_le 3 (Fin 133) _
    (fun _ => ((Fintype.card (Fin 133) : ℕ) : ℝ)⁻¹) (fun _ => by positivity) (sum_inv_card _)
    (fun v => ((v : ℕ) : ℝ) - 66) gy tape_hg (RowDecode.idx k) (RowDecode.idx l) (idx_ne hkl)
    t σ₁ σ₂ hσ₁ hσ₂
  rw [abs_of_pos ht] at hb
  rw [average_ternPi_uniform]
  exact hb

/-- **The head factor** (`bilinear_mgf_le` with `c = 2`, inputs `rerr 360 z j / 360` for uniform
`(z, j)`, signs `−σ₁, −σ₂`): at most `jsq (gM 360) t ^ 512`. -/
theorem head_factor_le {t : ℝ} (ht : 0 < t) {k l : Fin 281} (hkl : k ≠ l) {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    (average (ternPi 2) fun s =>
      average (uniformOfFintype (Fin 2 → Fin 512 → Fin 360)) fun cH =>
        headAvg t σ₁ σ₂ k l s cH) ≤ jsq (gM 360) t ^ 512 := by
  have hb := @bilinear_mgf_le 2 (ZMod q × Fin 360) _
    (fun _ => ((Fintype.card (ZMod q × Fin 360) : ℕ) : ℝ)⁻¹) (fun _ => by positivity)
    (sum_inv_card _) (fun x => (RowDecode.rerr 360 x.1 x.2 : ℝ) / 360) (gM 360) head_hg
    (RowDecode.idx k) (RowDecode.idx l) (idx_ne hkl) t (-σ₁) (-σ₂) (neg_sign hσ₁) (neg_sign hσ₂)
  rw [abs_of_pos ht] at hb
  have e : ∀ s, (average (uniformOfFintype (Fin 2 → Fin 512 → Fin 360)) fun cH =>
        headAvg t σ₁ σ₂ k l s cH) =
      average (uniformOfFintype (Fin 2 → Fin 512 → ZMod q × Fin 360)) fun w =>
        headExp t σ₁ σ₂ k l s fun i j => RowDecode.rerr 360 (w i j).1 (w i j).2 := fun s =>
    average_merge (fun Z cH => headExp t σ₁ σ₂ k l s fun i j => RowDecode.rerr 360 (Z i j) (cH i j))
  simp only [e]
  rw [average_ternPi_uniform]
  exact hb

/-- One tail coordinate: the moment generating function of `rerr 8 z j / 8` for uniform `(z, j)`
at `t σ`, `σ = ±1`, is at most `gM 8 t`. -/
theorem tail_coord_le {t : ℝ} (ht : 0 < t) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (average (uniformOfFintype (Fin 8)) fun j => average (uniformOfFintype (ZMod q)) fun z =>
      Real.exp ((t * σ) * ((RowDecode.rerr 8 z j : ℝ) / 8))) ≤ gM 8 t := by
  have : NeZero (8 : ℕ) := ⟨by norm_num⟩
  have h := rerr_mgf_le 8 coprime_eight ⟨4, rfl⟩ (t * σ)
  have habs : |t * σ| = t := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos ht]
  rw [habs] at h
  refine le_of_eq_of_le ?_ h
  simp only [average_uniform_eq, ZMod.card, Fintype.card_fin, mul_sum, div_eq_inv_mul, mul_inv,
    Nat.cast_ofNat]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring

/-- **The tail factor**: the tail rounding errors at the distinct coordinates `k` and `l` are
independent, so the averaged tail factor is at most `gM 8 t ^ 2`. -/
theorem tail_factor_le {t : ℝ} (ht : 0 < t) {k l : Fin 281} (hkl : k ≠ l) {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    average (uniformOfFintype (Fin 281 → Fin 8)) (tailAvg t σ₁ σ₂ k l) ≤ gM 8 t ^ 2 := by
  have h1 : ∀ J : Fin 281 → Fin 8, tailAvg t σ₁ σ₂ k l J =
      (average (uniformOfFintype (ZMod q)) fun z =>
          Real.exp ((t * σ₁) * ((RowDecode.rerr 8 z (J k) : ℝ) / 8))) *
        average (uniformOfFintype (ZMod q)) fun z =>
          Real.exp ((t * σ₂) * ((RowDecode.rerr 8 z (J l) : ℝ) / 8)) := fun J =>
    average_two_coord hkl (fun z => Real.exp ((t * σ₁) * ((RowDecode.rerr 8 z (J k) : ℝ) / 8)))
      (fun z => Real.exp ((t * σ₂) * ((RowDecode.rerr 8 z (J l) : ℝ) / 8)))
  have h2 := average_two_coord hkl
    (fun j : Fin 8 => average (uniformOfFintype (ZMod q)) fun z =>
      Real.exp ((t * σ₁) * ((RowDecode.rerr 8 z j : ℝ) / 8)))
    (fun j : Fin 8 => average (uniformOfFintype (ZMod q)) fun z =>
      Real.exp ((t * σ₂) * ((RowDecode.rerr 8 z j : ℝ) / 8)))
  have e : average (uniformOfFintype (Fin 281 → Fin 8)) (tailAvg t σ₁ σ₂ k l) = _ :=
    (congrArg _ (funext h1)).trans h2
  rw [e, sq]
  have b1 := tail_coord_le ht hσ₁
  have b2 := tail_coord_le ht hσ₂
  have n1 : 0 ≤ (average (uniformOfFintype (Fin 8)) fun j => average (uniformOfFintype (ZMod q))
      fun z => Real.exp ((t * σ₂) * ((RowDecode.rerr 8 z j : ℝ) / 8))) :=
    average_nonneg _ fun _ => average_nonneg _ fun _ => (Real.exp_pos _).le
  have n2 : 0 ≤ (average (uniformOfFintype (Fin 8)) fun j => average (uniformOfFintype (ZMod q))
      fun z => Real.exp ((t * σ₁) * ((RowDecode.rerr 8 z j : ℝ) / 8))) :=
    average_nonneg _ fun _ => average_nonneg _ fun _ => (Real.exp_pos _).le
  exact mul_le_mul b1 b2 n1 (n2.trans b1)

end Noise

open Noise Finset Cslib Cslib.Probability.PMF
open QromOT.BatchOT.Instance

/-- **The pair moment bound** (`Formula.PairBound`): for `t > 0`, every setup, branch, pair of
distinct coordinates and pair of signs, the exponential moment of `t (σ₁ n_k + σ₂ n_l)` is at
most `pairMgf t = J_{g_y}(t)^1536 · J_{g_360}(t)^1024 · g_8(t)²`. -/
theorem pairBound {t : ℝ} (ht : 0 < t) : PairBound t := by
  unfold PairBound
  intro A a k l hkl σ₁ σ₂ hσ₁ hσ₂
  simp only [← average_uniform]
  rw [average_swap]
  simp only [average_inner]
  rw [average_outer_factor a (tapeExp t σ₁ σ₂ k l) (tailAvg t σ₁ σ₂ k l) (headAvg t σ₁ σ₂ k l)]
  have hB := tape_factor_le ht hkl hσ₁ hσ₂
  have hT := tail_factor_le ht hkl hσ₁ hσ₂
  have hH := head_factor_le ht hkl hσ₁ hσ₂
  have h0B : 0 ≤ average (ternPi 3) fun e =>
      average (uniformOfFintype RowCipher.Tape) fun y => tapeExp t σ₁ σ₂ k l e y :=
    average_nonneg _ fun _ => average_nonneg _ fun _ => (Real.exp_pos _).le
  have h0T : 0 ≤ average (uniformOfFintype (Fin 281 → Fin 8)) (tailAvg t σ₁ σ₂ k l) :=
    average_nonneg _ fun _ => average_nonneg _ fun _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h0H : 0 ≤ average (ternPi 2) fun s =>
      average (uniformOfFintype (Fin 2 → Fin 512 → Fin 360)) fun cH =>
        headAvg t σ₁ σ₂ k l s cH :=
    average_nonneg _ fun _ => average_nonneg _ fun _ => average_nonneg _ fun _ =>
      (Real.exp_pos _).le
  calc _ ≤ jsq gy t ^ 768 * gM 8 t ^ 2 * jsq (gM 360) t ^ 512 :=
        mul_le_mul (mul_le_mul hB hT h0T (h0B.trans hB)) hH h0H
          (mul_nonneg (h0B.trans hB) (h0T.trans hT))
    _ = pairMgf t := by unfold pairMgf; ring

end QromOT.BatchOT.DecBound
