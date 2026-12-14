module

public import QromOT.Concrete.RowCipher
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Decoding the batch OT row ciphertext

The decoder of "The row ciphertext" in `sections/ot-batch-protocol.tex`: for a secret `s ∈ R²`,

  `w = (q/8) V - D - [sᵀ((q/360) U - D_U)]₂₈₁ (mod q)`,

each coordinate rounded to the nearer of `0` and `q/2` on the circle of circumference `q`
(zero on a tie), then `Hamming281.decode`.

**Scaled integers.** All arithmetic is done in `ℤ`, scaled by `2880 = 360 · 8`, and reduced
modulo `N = 2880 q` (`wScaled`). The scaled `w` is
`360 q V̄ - 2880 D̄ - [ŝᵀ(8 q Ū - 2880 D̄_U)]₂₈₁ mod N`, where `V̄, Ū, D̄, D̄_U` are the canonical
representatives and `ŝ` the signed (`valMinAbs`) lift of the coefficients of `s`; negacyclic
products of the lifted vectors are taken over `ℤ`. Since `ŝ` is integral this is well defined
modulo `N` and equals `2880 w`. The point `q/4` becomes `720 q`, and the bit is `1` exactly on
the open arc `(720 q, 2160 q)` (`roundBit`).

* `rerr_dvd`, `abs_rerr_le`: the rounding error of `Q_M`: `q · val (Q_M z j) ≡ M z̄ + rerr`
  modulo `M q`, with `|rerr| ≤ ⌊q/2⌋ + M/2`.
* `wScaled_honest`: on an honest ciphertext, coordinate `k` of the scaled `w` is
  `1440 q C(μ)ₖ + noiseₖ` modulo `N`.
* `dec_correct` **(B1)**: if at most one coordinate has `|noiseₖ| ≥ 720 q`, decoding returns `μ`.
* `dec_total` **(B2)**: `dec` is a total function of `(s, U, V, D, D_U)`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.RowDecode

open Finset Cslib
open QromOT.BatchOT.Ring512 (q R)
open QromOT.BatchOT.RowCipher

/-! ### The decoder -/

/-- The scaled modulus `N = 2880 q`. -/
abbrev N : ℕ := 2880 * q

/-- The signed lift of the coefficients of a ring vector to `(-q/2, q/2]`; on `{-1, 0, 1}` it is
the identity. -/
def liftR {m : ℕ} (s : Fin m → R) : Fin m → Fin 512 → ℤ :=
  fun i j => ((s i).coeffs j).valMinAbs

/-- Coordinate `k < 281` as a coefficient index. -/
def idx (k : Fin 281) : Fin 512 := Fin.castLE (by norm_num) k

/-- The head scaled by `2880 = 8 · 360`: `8 q Ū - 2880 D̄_U`. -/
def headScaled (U : Fin 2 → Fin 512 → ZMod 360) (DU : Fin 2 → R) : Fin 2 → Fin 512 → ℤ :=
  fun l j => 8 * q * ((U l j).val : ℤ) - 2880 * (((DU l).coeffs j).val : ℤ)

/-- The scaled decoding value `2880 w ∈ [0, 2880 q)`:
`360 q V̄ₖ - 2880 D̄ₖ - [ŝᵀ(8 q Ū - 2880 D̄_U)]ₖ mod 2880 q`. -/
def wScaled (s : Fin 2 → R) (U : Fin 2 → Fin 512 → ZMod 360) (V : Fin 281 → ZMod 8)
    (D : Fin 281 → ZMod q) (DU : Fin 2 → R) : Fin 281 → ℤ := fun k =>
  (360 * q * ((V k).val : ℤ) - 2880 * ((D k).val : ℤ) -
    innerPoly (liftR s) (headScaled U DU) (idx k)) % (N : ℤ)

/-- Round a scaled value in `[0, 2880 q)` to the nearer of `0` and `1440 q` (i.e. `q/2`) on the
circle: `1` strictly inside `(720 q, 2160 q)`, `0` otherwise (ties go to zero). -/
def roundBit (w : ℤ) : ZMod 2 := if 720 * (q : ℤ) < w ∧ w < 2160 * q then 1 else 0

/-- The total decoder `Dec(s, U, V, D)` for the head offset `D_U`. -/
def dec (s : Fin 2 → R) (U : Fin 2 → Fin 512 → ZMod 360) (V : Fin 281 → ZMod 8)
    (D : Fin 281 → ZMod q) (DU : Fin 2 → R) : Fin 272 → ZMod 2 :=
  Hamming281.decode fun k => roundBit (wScaled s U V D DU k)

/-- **(B2)** The decoder is total: it is defined on every head and tail in range, with no
validity condition, so it applies to malformed ciphertexts. -/
theorem dec_total (s : Fin 2 → R) (U : Fin 2 → Fin 512 → ZMod 360) (V : Fin 281 → ZMod 8)
    (D : Fin 281 → ZMod q) (DU : Fin 2 → R) :
    ∃ m : Fin 272 → ZMod 2, dec s U V D DU = m :=
  ⟨_, rfl⟩

/-! ### The rounding error -/

/-- The rounding error of `Q M z j`, in units of `1/M` of a `ℤ_q` step:
`q · val (Q M z j) ≡ M z̄ + rerr M z j (mod M q)`. -/
def rerr {q : ℕ} (M : ℕ) (z : ZMod q) (j : Fin M) : ℤ :=
  ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ) -
    ((M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ)) % (q : ℤ)

theorem rerr_dvd {q M : ℕ} [NeZero M] (z : ZMod q) (j : Fin M) :
    ((M : ℤ) * q) ∣ q * ((Rounding.Q M z j).val : ℤ) - (M * z.val + rerr M z j) := by
  set t : ℤ := (M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ) with ht
  have hQ : ((Rounding.Q M z j).val : ℤ) = (t / q) % M := by
    simp only [Rounding.Q]
    rw [ZMod.val_intCast]
  have e : (M : ℤ) * z.val + rerr M z j = t - t % q := by
    simp only [rerr, ht]; ring
  have h1 := Int.emod_add_mul_ediv t q
  have h2 := Int.emod_add_mul_ediv (t / q) M
  refine ⟨-((t / q) / M), ?_⟩
  rw [hQ, e]
  linear_combination h1 + (q : ℤ) * h2

/-- **Rounding error bound.** `|rerr M z j| ≤ ⌊q/2⌋ + ⌊M/2⌋`. -/
theorem abs_rerr_le {q M : ℕ} [NeZero q] (z : ZMod q) (j : Fin M) :
    |rerr M z j| ≤ (q / 2 : ℕ) + (M / 2 : ℕ) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 := Int.emod_nonneg ((M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ))
    hq.ne'
  have h2 := Int.emod_lt_of_pos ((M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ))
    hq
  have hj := j.isLt
  unfold rerr
  generalize ((M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ)) % (q : ℤ) = r
    at h1 h2 ⊢
  rw [abs_le]
  constructor <;> omega

/-! ### Integer lifts and negacyclic products -/

theorem coeffs_sum_mul {m : ℕ} (a b : Fin m → R) :
    (∑ l, a l * b l).coeffs = innerPoly (fun l => (a l).coeffs) (fun l => (b l).coeffs) := by
  simp [innerPoly]

theorem intCast_innerPoly {S : Type*} [CommRing S] {m n : ℕ} (a b : Fin m → Fin n → ℤ)
    (i : Fin n) :
    ((innerPoly a b i : ℤ) : S) =
      innerPoly (fun l j => (a l j : S)) (fun l j => (b l j : S)) i :=
  congrFun (map_innerPoly (Int.castRingHom S) a b) i

theorem innerPoly_lin {S : Type*} [CommRing S] {m n : ℕ} (b r r' : Fin m → Fin n → S)
    (c d : S) (i : Fin n) :
    innerPoly b (fun l j => c * r l j + d * r' l j) i =
      c * innerPoly b r i + d * innerPoly b r' i := by
  have h : (fun l j => c * r l j + d * r' l j) = c • r + d • r' := by
    funext l j; simp [smul_eq_mul]
  rw [h, innerPoly_add_right]
  simp only [innerPoly, Pi.smul_apply, negacyclicMul_smul, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]

/-- Scaling a congruence modulo `m` by `c` gives a congruence modulo `c m`. -/
theorem cast_mul_eq_zero {m c x : ℤ} (h : m ∣ x) (hN : (N : ℤ) = c * m) :
    ((c * x : ℤ) : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN]
  exact mul_dvd_mul_left c h

theorem dvd_sub_of_cast_eq {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) :
    (n : ℤ) ∣ a - b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  exact dvd_sub_comm.mp h

/-! ### Honest decryption -/

/-- The canonical lifts `[0, q)` of the coefficients of a ring vector. -/
def liftVal {m : ℕ} (a : Fin m → R) : Fin m → Fin 512 → ℤ :=
  fun l j => (((a l).coeffs j).val : ℤ)

/-- The rounding errors of the head coefficients. -/
def headErr (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 360) : Fin 2 → Fin 512 → ℤ :=
  fun l j => rerr 360 (((A.transpose.mulVec (tapeR y) + DU) l).coeffs j) (cH l j)

/-- The rounding errors of the tail coefficients. -/
def tailErr (P : Fin 3 → R) (D : Fin 281 → ZMod q) (y : Tape) (J : Fin 281 → Fin 8) :
    Fin 281 → ℤ :=
  fun k => rerr 8 ((Ring512.tail (Ring512.inner P (tapeR y)) + D) k) (J k)

/-- The unwrapped coefficient error of an honest decryption, scaled by `2880`:
`2880 [êᵀŷ]ₖ + 360 E_V,ₖ - 8 [ŝᵀ E_H]ₖ`. In units of `ℤ_q` this is
`[eᵀy]ₖ + E_V,ₖ / 8 - [sᵀ E_H]ₖ / 360`: the key error times the tape, the tail rounding error
(`(q/8) V̄ - z̄`), and `s` times the head rounding errors (`(q/360) Ū - h̄`). -/
def noise (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (s : Fin 2 → R) (e : Fin 3 → R)
    (D : Fin 281 → ZMod q) (y : Tape) (cH : Fin 2 → Fin 512 → Fin 360) (J : Fin 281 → Fin 8) :
    Fin 281 → ℤ := fun k =>
  2880 * innerPoly (liftR e) (tapeZ y) (idx k) + 360 * tailErr (A.mulVec s + e) D y J k -
    8 * innerPoly (liftR s) (headErr A DU y cH) (idx k)

/-- `(As + e)ᵀ y = sᵀ (Aᵀ y) + eᵀ y`. -/
theorem inner_honest (A : Matrix (Fin 3) (Fin 2) R) (s : Fin 2 → R) (e y : Fin 3 → R) :
    Ring512.inner (A.mulVec s + e) y =
      (∑ l, s l * (A.transpose.mulVec y) l) + ∑ i, e i * y i := by
  simp only [Ring512.inner, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

theorem natCast_val_int (x : ZMod q) : (((x.val : ℤ)) : ZMod q) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The head scaled by `2880`, modulo `N`: `8 q Ū - 2880 D̄_U ≡ 2880 [Aᵀy] + 8 E_H`. -/
theorem headScaled_honest (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 360) (l : Fin 2) (j : Fin 512) :
    ((headScaled (head A DU y cH) DU l j : ℤ) : ZMod N) =
      2880 * ((liftVal (A.transpose.mulVec (tapeR y)) l j : ℤ) : ZMod N) +
        8 * ((headErr A DU y cH l j : ℤ) : ZMod N) := by
  have d1 := rerr_dvd (M := 360) (((A.transpose.mulVec (tapeR y) + DU) l).coeffs j) (cH l j)
  have c1 := cast_mul_eq_zero (c := 8) d1 (by norm_num)
  have m2 : (((((A.transpose.mulVec (tapeR y) + DU) l).coeffs j).val : ℤ) : ZMod q) =
      ((liftVal (A.transpose.mulVec (tapeR y)) l j + (((DU l).coeffs j).val : ℤ) : ℤ) :
        ZMod q) := by
    rw [Int.cast_add, natCast_val_int, liftVal, natCast_val_int, natCast_val_int]
    rfl
  have c2 := cast_mul_eq_zero (c := 2880) (dvd_sub_of_cast_eq m2) (by norm_num)
  have hU : head A DU y cH l j =
      Rounding.Q 360 (((A.transpose.mulVec (tapeR y) + DU) l).coeffs j) (cH l j) := rfl
  rw [headScaled, hU, headErr]
  push_cast at c1 c2 ⊢
  linear_combination c1 + c2

/-- The tail input, modulo `q`: `z̄ₖ ≡ [ŝᵀ ⌈Aᵀy⌉ + êᵀŷ]ₖ + D̄ₖ`. -/
theorem tail_honest (A : Matrix (Fin 3) (Fin 2) R) (s : Fin 2 → R) (e : Fin 3 → R)
    (D : Fin 281 → ZMod q) (y : Tape) (k : Fin 281) :
    ((((Ring512.tail (Ring512.inner (A.mulVec s + e) (tapeR y)) + D) k).val : ℤ) : ZMod q) =
      ((innerPoly (liftR s) (liftVal (A.transpose.mulVec (tapeR y))) (idx k) +
        innerPoly (liftR e) (tapeZ y) (idx k) + ((D k).val : ℤ) : ℤ) : ZMod q) := by
  have e1 : (Ring512.tail (Ring512.inner (A.mulVec s + e) (tapeR y)) + D) k =
      innerPoly (fun l => (s l).coeffs) (fun l => (A.transpose.mulVec (tapeR y) l).coeffs)
          (idx k) +
        innerPoly (fun i => (e i).coeffs) (fun i => (tapeR y i).coeffs) (idx k) + D k := by
    change (Ring512.inner (A.mulVec s + e) (tapeR y)).coeffs (idx k) + D k = _
    rw [inner_honest, Negacyclic.coeffs_add, coeffs_sum_mul, coeffs_sum_mul]
    rfl
  rw [natCast_val_int, e1, Int.cast_add, Int.cast_add, natCast_val_int, intCast_innerPoly,
    intCast_innerPoly]
  have hs : ∀ {m : ℕ} (t : Fin m → R),
      (fun l j => ((liftR t l j : ℤ) : ZMod q)) = fun l => (t l).coeffs := by
    intro m t
    funext l j
    exact ZMod.coe_valMinAbs _
  have ha : (fun l j => ((liftVal (A.transpose.mulVec (tapeR y)) l j : ℤ) : ZMod q)) =
      fun l => (A.transpose.mulVec (tapeR y) l).coeffs := by
    funext l j
    exact natCast_val_int _
  rw [hs, hs, ha]
  rfl

/-- On an honest ciphertext, coordinate `k` of the scaled decoding value is
`1440 q C(μ)ₖ + noiseₖ` modulo `2880 q`. -/
theorem wScaled_honest (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (s : Fin 2 → R)
    (e : Fin 3 → R) (D : Fin 281 → ZMod q) (μ : Fin 272 → ZMod 2) (y : Tape)
    (cH : Fin 2 → Fin 512 → Fin 360) (J : Fin 281 → Fin 8) (k : Fin 281) :
    ((wScaled s (head A DU y cH) (tailCt (A.mulVec s + e) D μ y J) D DU k : ℤ) : ZMod N) =
      ((1440 * q * ((Hamming281.encode μ k).val : ℤ) + noise A DU s e D y cH J k : ℤ) :
        ZMod N) := by
  -- the head
  have FX : ((innerPoly (liftR s) (headScaled (head A DU y cH) DU) (idx k) : ℤ) : ZMod N) =
      2880 * ((innerPoly (liftR s) (liftVal (A.transpose.mulVec (tapeR y))) (idx k) : ℤ) :
        ZMod N) + 8 * ((innerPoly (liftR s) (headErr A DU y cH) (idx k) : ℤ) : ZMod N) := by
    rw [intCast_innerPoly, intCast_innerPoly, intCast_innerPoly]
    have : (fun l j => ((headScaled (head A DU y cH) DU l j : ℤ) : ZMod N)) =
        fun l j => 2880 * ((liftVal (A.transpose.mulVec (tapeR y)) l j : ℤ) : ZMod N) +
          8 * ((headErr A DU y cH l j : ℤ) : ZMod N) :=
      funext fun l => funext fun j => headScaled_honest A DU y cH l j
    rw [this, innerPoly_lin]
  -- the tail
  have hV : tailCt (A.mulVec s + e) D μ y J k =
      Rounding.Q 8 ((Ring512.tail (Ring512.inner (A.mulVec s + e) (tapeR y)) + D) k) (J k) +
        4 * (((Hamming281.encode μ k).val : ℕ) : ZMod 8) := by
    simp only [tailCt, Rounding.Qvec, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    rfl
  have mV : ((((tailCt (A.mulVec s + e) D μ y J k).val : ℤ)) : ZMod 8) =
      ((((Rounding.Q 8 ((Ring512.tail (Ring512.inner (A.mulVec s + e) (tapeR y)) + D) k)
        (J k)).val : ℤ) + 4 * (((Hamming281.encode μ k).val : ℕ) : ℤ) : ℤ) : ZMod 8) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      Int.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hV]
  have c1 := cast_mul_eq_zero (c := 360 * q) (dvd_sub_of_cast_eq mV) (by norm_num)
  have d2 := rerr_dvd (M := 8)
    ((Ring512.tail (Ring512.inner (A.mulVec s + e) (tapeR y)) + D) k) (J k)
  have c2 := cast_mul_eq_zero (c := 360) d2 (by norm_num)
  have c3 := cast_mul_eq_zero (c := 2880) (dvd_sub_of_cast_eq (tail_honest A s e D y k))
    (by norm_num)
  have hEV : tailErr (A.mulVec s + e) D y J k =
      rerr 8 ((Ring512.tail (Ring512.inner (A.mulVec s + e) (tapeR y)) + D) k) (J k) := rfl
  rw [wScaled, ZMod.intCast_mod, noise, hEV]
  push_cast at c1 c2 c3 FX ⊢
  rw [FX]
  linear_combination c1 + c2 + c3

/-- The rounding of a value `1440 q c + n mod 2880 q` with `c ∈ {0, 1}` and `|n| < 720 q`
returns `c`. -/
theorem roundBit_emod {c n : ℤ} (hc : c = 0 ∨ c = 1) (hn : |n| < 720 * q) :
    roundBit ((1440 * q * c + n) % (N : ℤ)) = if c = 1 then 1 else 0 := by
  rw [abs_lt] at hn
  have key : (720 * (q : ℤ) < (1440 * q * c + n) % (N : ℤ) ∧
      (1440 * q * c + n) % (N : ℤ) < 2160 * q) ↔ c = 1 := by
    simp only [N, q] at hn ⊢
    push_cast at hn ⊢
    omega
  unfold roundBit
  split_ifs with h2 h3 h3
  · rfl
  · exact absurd (key.1 h2) h3
  · exact absurd (key.2 h3) h2
  · rfl

theorem zmod2_val_cases : ∀ x : ZMod 2, ((x.val : ℤ) = 0 ∨ (x.val : ℤ) = 1) := by decide

theorem zmod2_ite_val : ∀ x : ZMod 2, (if (x.val : ℤ) = 1 then (1 : ZMod 2) else 0) = x := by
  decide

/-- **(B1) Deterministic correctness.** For an honest key `P = A s + e` and an honestly formed
ciphertext on tape `y` with coins `cH, J`, if at most one of the 281 coordinates has scaled
noise `|noiseₖ| ≥ 720 q` (that is, unscaled noise at least `q/4`), decoding returns `μ`. -/
theorem dec_correct (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (s : Fin 2 → R)
    (e : Fin 3 → R) (P : Fin 3 → R) (hP : P = A.mulVec s + e) (D : Fin 281 → ZMod q)
    (μ : Fin 272 → ZMod 2) (y : Tape) (cH : Fin 2 → Fin 512 → Fin 360) (J : Fin 281 → Fin 8)
    (hnoise : #{k | 720 * (q : ℤ) ≤ |noise A DU s e D y cH J k|} ≤ 1) :
    dec s (head A DU y cH) (tailCt P D μ y J) D DU = μ := by
  subst hP
  have hgood : ∀ k, |noise A DU s e D y cH J k| < 720 * q →
      roundBit (wScaled s (head A DU y cH) (tailCt (A.mulVec s + e) D μ y J) D DU k) =
        Hamming281.encode μ k := by
    intro k hk
    have h := wScaled_honest A DU s e D μ y cH J k
    rw [ZMod.intCast_eq_intCast_iff'] at h
    have hw : wScaled s (head A DU y cH) (tailCt (A.mulVec s + e) D μ y J) D DU k =
        (1440 * q * ((Hamming281.encode μ k).val : ℤ) + noise A DU s e D y cH J k) %
          (N : ℤ) := by
      rw [← h, wScaled, Int.emod_emod_of_dvd _ (dvd_refl _)]
    rw [hw, roundBit_emod (zmod2_val_cases _) hk, zmod2_ite_val]
  set r : Fin 281 → ZMod 2 :=
    fun k => roundBit (wScaled s (head A DU y cH) (tailCt (A.mulVec s + e) D μ y J) D DU k)
    with hr
  have hdec : dec s (head A DU y cH) (tailCt (A.mulVec s + e) D μ y J) D DU =
      Hamming281.decode (Hamming281.encode μ + (r - Hamming281.encode μ)) := by
    rw [add_sub_cancel]
    rfl
  rw [hdec]
  apply Hamming281.decode_encode_add
  refine le_trans (card_le_card fun k hk => ?_) hnoise
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  by_contra hlt
  exact hk (by rw [Pi.sub_apply]; exact sub_eq_zero.2 (hgood k (lt_of_not_ge hlt)))

end QromOT.BatchOT.RowDecode
