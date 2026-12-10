module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Data.Nat.Bitwise

/-!
# The field `GF(2⁶⁴)` of the batch oblivious transfer

The protocol's check and output maps work in
`F = 𝔽₂[Z]/(Z⁶⁴ + Z⁴ + Z³ + Z + 1)`. This file

* proves that `poly64 = X⁶⁴ + X⁴ + X³ + X + 1` is irreducible over `𝔽₂` by Rabin's criterion,
  with the two computational facts checked by kernel evaluation on bitmask polynomials;
* defines `F64 = AdjoinRoot poly64` with `2⁶⁴` elements;
* gives the coordinate maps in the polynomial basis (`ofBits`) and in its trace-dual basis
  (`ofDualBits`), the packing maps `pack169` and `blk128`, the projection `P41`;
* defines the Gray-coded evaluation points `point j` and proves them distinct.

## Bitmask polynomials

A natural number `n` stands for the polynomial `toPoly n = ∑ᵢ bitᵢ(n) Xⁱ` over `𝔽₂`.
Addition is `xor`, multiplication by `Xᵏ` is a left shift and `clmul` is carry-less
multiplication. Division by `poly64` (`pdiv`) is only computed, never proved correct:
every use checks the identity `a = q · poly64 + r` on bitmasks, and the kernel evaluates
these checks.
-/

@[expose] public section

namespace EchoOT.BatchOT.Field64

open Polynomial Module

/-! ### The polynomial -/

/-- The defining polynomial `X⁶⁴ + X⁴ + X³ + X + 1` of `GF(2⁶⁴)`. -/
noncomputable def poly64 : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1

theorem poly64_natDegree : poly64.natDegree = 64 := by
  unfold poly64; compute_degree!

theorem poly64_monic : poly64.Monic := by
  unfold poly64; monicity!

/-! ### Bitmask polynomials over `𝔽₂` -/

/-- The polynomial over `𝔽₂` whose coefficient of `Xⁱ` is bit `i` of `n`. -/
noncomputable def toPoly (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, monomial i (if n.testBit i then 1 else 0)

theorem coeff_toPoly (n k : ℕ) : (toPoly n).coeff k = if n.testBit k then 1 else 0 := by
  simp only [toPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hk
    rw [Finset.mem_range, not_lt] at hk
    have : n.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_le_of_lt hk Nat.lt_two_pow_self)
    simp [this]

theorem toPoly_zero : toPoly 0 = 0 := by
  simp [toPoly]

theorem toPoly_xor (a b : ℕ) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  simp only [coeff_toPoly, coeff_add, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem toPoly_shiftLeft (a k : ℕ) : toPoly (a <<< k) = X ^ k * toPoly a := by
  ext i
  rw [coeff_X_pow_mul', coeff_toPoly, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i <;> simp [h, coeff_toPoly]

theorem toPoly_two_pow (n : ℕ) : toPoly (2 ^ n) = X ^ n := by
  ext k
  rw [coeff_toPoly, coeff_X_pow, Nat.testBit_two_pow]
  rcases eq_or_ne k n with rfl | h
  · simp
  · simp [h, Ne.symm h]

theorem toPoly_two : toPoly 2 = X := by
  simpa using toPoly_two_pow 1

theorem toPoly_one : toPoly 1 = 1 := by
  simpa using toPoly_two_pow 0

theorem toPoly_mod_two_pow_succ (b n : ℕ) :
    toPoly (b % 2 ^ (n + 1)) =
      toPoly (b % 2 ^ n) + monomial n (if b.testBit n then 1 else 0) := by
  ext k
  rw [coeff_add, coeff_toPoly, coeff_toPoly, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    coeff_monomial]
  rcases lt_trichotomy k n with h | rfl | h
  · have h' : k < n + 1 := by omega
    simp [h, h', h.ne']
  · simp
  · have h1 : ¬ k < n + 1 := by omega
    have h2 : ¬ k < n := by omega
    simp [h1, h2, h.ne]

/-- Carry-less multiplication by the lowest `n` bits of `b`. -/
def clmulAux (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => clmulAux a b n ^^^ (if b.testBit n then a <<< n else 0)

/-- Carry-less multiplication of bitmasks; it multiplies the polynomials when `b < 2¹²⁸`. -/
def clmul (a b : ℕ) : ℕ := clmulAux a b 128

theorem toPoly_clmulAux (a b n : ℕ) :
    toPoly (clmulAux a b n) = toPoly a * toPoly (b % 2 ^ n) := by
  induction n with
  | zero => simp [clmulAux, Nat.mod_one, toPoly_zero]
  | succ n ih =>
    rw [clmulAux, toPoly_xor, ih, toPoly_mod_two_pow_succ, mul_add]
    congr 1
    split <;> simp [toPoly_shiftLeft, toPoly_zero, mul_comm, monomial_one_right_eq_X_pow, *]

theorem toPoly_clmul (a b : ℕ) (hb : b < 2 ^ 128) :
    toPoly (clmul a b) = toPoly a * toPoly b := by
  rw [clmul, toPoly_clmulAux, Nat.mod_eq_of_lt hb]

/-- Bitmask of `poly64`. -/
def polyBits : ℕ := 2 ^ 64 + 2 ^ 4 + 2 ^ 3 + 2 + 1

theorem polyBits_lt : polyBits < 2 ^ 128 := by decide +kernel

theorem toPoly_polyBits : toPoly polyBits = poly64 := by
  have : polyBits = 2 ^ 64 ^^^ 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^ 1 ^^^ 2 ^ 0 := by decide +kernel
  rw [this]
  simp only [toPoly_xor, toPoly_two_pow]
  simp [poly64]

/-- Long division by `poly64` of a bitmask below `2¹²⁸`, returning quotient and remainder.
It is never proved correct; results are checked where they are used. -/
def pdivAux : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, qr => qr
  | k + 1, (q, r) =>
    if r.testBit (k + 64) then pdivAux k (q ^^^ (1 <<< k), r ^^^ (polyBits <<< k))
    else pdivAux k (q, r)

/-- Quotient and remainder modulo `poly64`. -/
def pdiv (a : ℕ) : ℕ × ℕ := pdivAux 64 (0, a)

/-- Squaring modulo `poly64`. -/
def sqStep (s : ℕ) : ℕ := (pdiv (clmul s s)).2

/-- `n` successive squarings modulo `poly64`. -/
def sqIter : ℕ → ℕ → ℕ
  | 0, s => s
  | n + 1, s => sqIter n (sqStep s)

/-- Checks each of `n` successive squarings: `s² = q · poly64 + sqStep s` on bitmasks. -/
def chainOK : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, s =>
    (s < 2 ^ 128 && clmul s s == clmul (pdiv (clmul s s)).1 polyBits ^^^ sqStep s) &&
      chainOK n (sqStep s)

theorem chainOK_sound : ∀ n s, chainOK n s = true →
    AdjoinRoot.mk poly64 (toPoly s) ^ (2 ^ n) = AdjoinRoot.mk poly64 (toPoly (sqIter n s))
  | 0, s, _ => by simp [sqIter]
  | n + 1, s, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hs, hc⟩, hn⟩ := h
    have key : AdjoinRoot.mk poly64 (toPoly s) ^ 2 =
        AdjoinRoot.mk poly64 (toPoly (sqStep s)) := by
      have := congrArg (fun m => AdjoinRoot.mk poly64 (toPoly m)) hc
      simp only [toPoly_clmul _ _ hs, toPoly_xor, toPoly_clmul _ _ polyBits_lt, toPoly_polyBits,
        map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add] at this
      rw [sq, this]
    rw [pow_succ', pow_mul, key, chainOK_sound n _ hn]
    rfl

/-! ### Rabin's test for `poly64` -/

/-- `X^(2³²) mod poly64`, as a bitmask. -/
def r32 : ℕ := 6656922126492271877

/-- The inverse of `X^(2³²) - X` modulo `poly64`, as a bitmask (a Bézout certificate). -/
def u32 : ℕ := 6037868468195985863

theorem root_pow_two_pow_32 :
    AdjoinRoot.root poly64 ^ (2 ^ 32) = AdjoinRoot.mk poly64 (toPoly r32) := by
  have h1 : chainOK 32 2 = true := by decide +kernel
  have h2 : sqIter 32 2 = r32 := by decide +kernel
  rw [← AdjoinRoot.mk_X, ← toPoly_two, chainOK_sound 32 2 h1, h2]

theorem root_pow_two_pow_64 : AdjoinRoot.root poly64 ^ (2 ^ 64) = AdjoinRoot.root poly64 := by
  have h1 : chainOK 32 r32 = true := by decide +kernel
  have h2 : sqIter 32 r32 = 2 := by decide +kernel
  rw [show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, pow_mul, root_pow_two_pow_32,
    chainOK_sound 32 r32 h1, h2, toPoly_two, AdjoinRoot.mk_X]

theorem dvd_X_pow_two_pow_64_sub_X : poly64 ∣ X ^ (2 ^ 64) - X := by
  rw [← AdjoinRoot.mk_eq_mk, map_pow, AdjoinRoot.mk_X, root_pow_two_pow_64]

theorem dvd_X_pow_two_pow_32_sub : poly64 ∣ X ^ (2 ^ 32) - toPoly r32 := by
  rw [← AdjoinRoot.mk_eq_mk, map_pow, AdjoinRoot.mk_X, root_pow_two_pow_32]

theorem bezout32 : ∃ q, toPoly u32 * (toPoly r32 + X) = q * poly64 + 1 := by
  have h : clmul u32 (r32 ^^^ 2) = clmul (pdiv (clmul u32 (r32 ^^^ 2))).1 polyBits ^^^ 1 := by
    decide +kernel
  have hlt : r32 ^^^ 2 < 2 ^ 128 := by decide +kernel
  refine ⟨toPoly (pdiv (clmul u32 (r32 ^^^ 2))).1, ?_⟩
  have := congrArg toPoly h
  rwa [toPoly_clmul _ _ hlt, toPoly_xor, toPoly_two, toPoly_xor, toPoly_clmul _ _ polyBits_lt,
    toPoly_polyBits, toPoly_one] at this

/-- Every irreducible factor of `poly64` has degree `64`. -/
theorem natDegree_eq_of_irreducible_dvd {g : (ZMod 2)[X]} (hg : Irreducible g)
    (hgf : g ∣ poly64) : g.natDegree = 64 := by
  have h64 : g.natDegree ∣ 2 ^ 6 :=
    hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      (by rw [Nat.card_zmod]; exact hgf.trans dvd_X_pow_two_pow_64_sub_X)
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h64
  by_contra hne
  have hk5 : k ≤ 5 := by
    by_contra h
    exact hne (by rw [hk', show k = 6 by omega]; norm_num)
  have h32 : g.natDegree ∣ 32 := by
    rw [hk']; exact (Nat.pow_dvd_pow 2 hk5).trans (by norm_num)
  have hg32 : g ∣ X ^ (2 ^ 32) - X := by
    have := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 32)).1 h32
    rwa [Nat.card_zmod] at this
  have hr : g ∣ toPoly r32 + X := by
    have := dvd_sub hg32 (hgf.trans dvd_X_pow_two_pow_32_sub)
    rwa [sub_sub_sub_cancel_left, CharTwo.sub_eq_add] at this
  obtain ⟨q, hq⟩ := bezout32
  have h1 : g ∣ 1 := by
    have := dvd_sub (dvd_mul_of_dvd_right hr (toPoly u32)) (dvd_mul_of_dvd_right hgf q)
    rwa [hq, add_sub_cancel_left] at this
  exact hg.not_isUnit (isUnit_of_dvd_one h1)

/-- `X⁶⁴ + X⁴ + X³ + X + 1` is irreducible over `𝔽₂`. -/
theorem poly64_irreducible : Irreducible poly64 := by
  refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    rw [poly64_natDegree] at this
    omega
  · by_cases ha : IsUnit a
    · exact Or.inl ha
    right
    have hf0 : poly64 ≠ 0 := poly64_monic.ne_zero
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hf0 hab
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hf0 hab
    obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
    have h1 := natDegree_eq_of_irreducible_dvd hg (hga.trans ⟨b, hab⟩)
    have h2 := natDegree_le_of_dvd hga ha0
    have h3 : poly64.natDegree = a.natDegree + b.natDegree := by
      rw [hab, natDegree_mul ha0 hb0]
    rw [poly64_natDegree] at h3
    have hb : b.natDegree = 0 := by omega
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hb0, hb]
    rfl

instance : Fact (Irreducible poly64) := ⟨poly64_irreducible⟩

/-! ### The field -/

/-- `GF(2⁶⁴) = 𝔽₂[Z]/(Z⁶⁴ + Z⁴ + Z³ + Z + 1)`. -/
abbrev F64 := AdjoinRoot poly64

/-- The polynomial basis `1, Z, …, Z⁶³`. -/
noncomputable def polyBasis : Basis (Fin 64) (ZMod 2) F64 :=
  (AdjoinRoot.powerBasis' poly64_monic).basis.reindex (finCongr poly64_natDegree)

theorem polyBasis_apply (i : Fin 64) : polyBasis i = AdjoinRoot.root poly64 ^ (i : ℕ) := by
  simp [polyBasis]
  rfl

instance : Module.Finite (ZMod 2) F64 := .of_basis polyBasis

noncomputable instance : Fintype F64 := Fintype.ofEquiv _ polyBasis.equivFun.symm.toEquiv

instance : CharP F64 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F64).injective 2

theorem card_F64 : Fintype.card F64 = 2 ^ 64 := by
  rw [Module.card_fintype polyBasis]
  simp

/-! ### Coordinates -/

/-- Coordinates in the polynomial basis: bit `i` is the coefficient of `Zⁱ`. -/
noncomputable def ofBits : (Fin 64 → ZMod 2) ≃ₗ[ZMod 2] F64 := polyBasis.equivFun.symm

theorem ofBits_apply (e : Fin 64 → ZMod 2) :
    ofBits e = ∑ i, e i • AdjoinRoot.root poly64 ^ (i : ℕ) := by
  simp [ofBits, Basis.equivFun_symm_apply, polyBasis_apply]

/-- The basis trace-dual to the polynomial basis. -/
noncomputable def dualBasis : Basis (Fin 64) (ZMod 2) F64 :=
  (Algebra.traceForm (ZMod 2) F64).dualBasis (traceForm_nondegenerate (ZMod 2) F64) polyBasis

/-- Coordinates in the trace-dual basis of `1, Z, …, Z⁶³`. -/
noncomputable def ofDualBits : (Fin 64 → ZMod 2) ≃ₗ[ZMod 2] F64 := dualBasis.equivFun.symm

theorem trace_polyBasis_mul_dualBasis (i j : Fin 64) :
    Algebra.trace (ZMod 2) F64 (polyBasis i * dualBasis j) = if i = j then 1 else 0 := by
  have := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate (ZMod 2) F64)
    (Algebra.traceForm_isSymm (ZMod 2)) polyBasis i j
  simpa [dualBasis, Algebra.traceForm_apply] using this

/-- The defining property of the trace-dual coordinates. -/
theorem trace_ofBits_mul_ofDualBits (e x : Fin 64 → ZMod 2) :
    Algebra.trace (ZMod 2) F64 (ofBits e * ofDualBits x) = ∑ i, e i * x i := by
  simp only [ofBits, ofDualBits, Basis.equivFun_symm_apply, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, map_sum, map_smul, trace_polyBasis_mul_dualBasis, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem trace_root_pow_mul_ofDualBits (x : Fin 64 → ZMod 2) (i : Fin 64) :
    Algebra.trace (ZMod 2) F64 (AdjoinRoot.root poly64 ^ (i : ℕ) * ofDualBits x) = x i := by
  have := trace_ofBits_mul_ofDualBits (Pi.single i 1) x
  rwa [ofBits_apply, Finset.sum_eq_single i (by intro j _ hj; simp [hj]) (by simp),
    Pi.single_eq_same, one_smul, Finset.sum_eq_single i (by intro j _ hj; simp [hj]) (by simp),
    Pi.single_eq_same, one_mul] at this

/-! ### Packing maps -/

/-- Bits `64k, …, 64k + 63` of `x`, with zeros beyond bit 168. -/
noncomputable def group169 (k : Fin 3) : (Fin 169 → ZMod 2) →ₗ[ZMod 2] (Fin 64 → ZMod 2) :=
  LinearMap.pi fun i => if h : 64 * (k : ℕ) + i < 169 then LinearMap.proj ⟨_, h⟩ else 0

theorem group169_apply (k : Fin 3) (x : Fin 169 → ZMod 2) (i : Fin 64) :
    group169 k x i = if h : 64 * (k : ℕ) + i < 169 then x ⟨_, h⟩ else 0 := by
  simp only [group169, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Pack 169 bits into three field elements through the trace-dual coordinates:
bits 0–63, 64–127 and 128–168 (followed by 23 zero bits). -/
noncomputable def pack169 : (Fin 169 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → F64) :=
  LinearMap.pi fun k => ofDualBits.toLinearMap ∘ₗ group169 k

theorem pack169_apply (x : Fin 169 → ZMod 2) (k : Fin 3) :
    pack169 x k = ofDualBits (group169 k x) := rfl

theorem pack169_injective : Function.Injective pack169 := by
  intro x y h
  funext j
  obtain ⟨j, hj⟩ := j
  have hk : j / 64 < 3 := by omega
  have := congrFun (ofDualBits.injective ((pack169_apply x _).symm.trans
    ((congrFun h ⟨j / 64, hk⟩).trans (pack169_apply y _)))) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩
  have e : 64 * (j / 64) + j % 64 = j := Nat.div_add_mod j 64
  simp only [group169_apply, e, hj] at this
  exact this

/-- Split 128 bits into two field elements in the polynomial basis. -/
noncomputable def blk128 : (Fin 128 → ZMod 2) →ₗ[ZMod 2] F64 × F64 :=
  (ofBits.toLinearMap ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : Fin 64 => ⟨i, by omega⟩)).prod
    (ofBits.toLinearMap ∘ₗ
      LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : Fin 64 => ⟨64 + i, by omega⟩))

theorem blk128_apply (w : Fin 128 → ZMod 2) :
    blk128 w = (ofBits (fun i => w ⟨i, by omega⟩), ofBits (fun i => w ⟨64 + i, by omega⟩)) :=
  rfl

theorem blk128_injective : Function.Injective blk128 := by
  intro w w' h
  rw [blk128_apply, blk128_apply, Prod.mk.injEq] at h
  have h1 := congrFun (ofBits.injective h.1)
  have h2 := congrFun (ofBits.injective h.2)
  funext j
  obtain ⟨j, hj⟩ := j
  by_cases hj' : j < 64
  · exact h1 ⟨j, hj'⟩
  · have e : 64 + (j - 64) = j := by omega
    have := h2 ⟨j - 64, by omega⟩
    simp only [e] at this
    exact this

/-- The lowest 41 polynomial-basis coefficients. -/
noncomputable def P41 : F64 →ₗ[ZMod 2] (Fin 41 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE (by norm_num)) ∘ₗ ofBits.symm.toLinearMap

theorem P41_apply (x : F64) (i : Fin 41) :
    P41 x i = ofBits.symm x (Fin.castLE (by norm_num) i) := rfl

theorem P41_surjective : Function.Surjective P41 := by
  intro y
  refine ⟨ofBits (fun i => if h : (i : ℕ) < 41 then y ⟨i, h⟩ else 0), ?_⟩
  funext i
  simp [P41_apply]

/-! ### Evaluation points -/

/-- The binary reflected Gray code. -/
def gray (j : ℕ) : ℕ := j ^^^ (j / 2)

theorem gray_injective : Function.Injective gray := by
  intro a b h
  have hbit : ∀ i, (a.testBit i ^^ b.testBit i) = (a.testBit (i + 1) ^^ b.testBit (i + 1)) := by
    intro i
    have := congrArg (fun n => n.testBit i) h
    simp only [gray, Nat.testBit_xor, Nat.testBit_div_two] at this
    revert this
    cases a.testBit i <;> cases b.testBit i <;> cases a.testBit (i + 1) <;>
      cases b.testBit (i + 1) <;> decide
  have hc2 : (a ^^^ b) / 2 = a ^^^ b := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor]
    exact (hbit i).symm
  have hc0 : a ^^^ b = 0 := by omega
  exact Nat.eq_of_testBit_eq fun i => by
    have := congrArg (fun n => n.testBit i) hc0
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases a.testBit i <;> cases b.testBit i <;> decide

theorem gray_lt {j : ℕ} (hj : j < 2 ^ 11) : gray j < 2 ^ 11 :=
  Nat.xor_lt_two_pow hj (by omega)

/-- The evaluation point `t_j`: the Gray code of `j` in the polynomial basis,
least significant bit first. -/
noncomputable def point (j : Fin 1989) : F64 :=
  ofBits (fun i => if (gray j).testBit i then 1 else 0)

theorem point_injective : Function.Injective point := by
  intro a b h
  have h1 := ofBits.injective h
  have hg : gray a = gray b := Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 64
    · have := congrFun h1 ⟨i, hi⟩
      simp only at this
      revert this
      cases (gray a).testBit i <;> cases (gray b).testBit i <;> decide
    · have hle : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (gray_lt (by omega)) hle),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (gray_lt (by omega)) hle)]
  exact Fin.ext (gray_injective hg)

end EchoOT.BatchOT.Field64
