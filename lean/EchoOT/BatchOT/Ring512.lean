module

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime

/-!
# The ring `ℤ_q[X] / (X⁵¹² + 1)` of the batch OT row ciphertext

`q = 65437` is a prime with `q ≡ 5 mod 8`, and `R = ℤ_q[X] / (X⁵¹² + 1)` is
`Cslib.Negacyclic (ZMod q) 512`, the negacyclic ring on coefficient vectors.

`c = 572` is a square root of `-1`, so `X⁵¹² + 1 = (X²⁵⁶ - c)(X²⁵⁶ + c)`
(`exists_sqrt_neg_one`), and both factors are irreducible (`irreducible_factors`): a root of
`X²⁵⁶ ∓ c` has multiplicative order `1024`, and `1024 ∤ qᵏ - 1` for `0 < k < 256`, so every
irreducible factor has degree at least `256`. Evaluating at the two roots gives ring maps from
`R` to two fields whose kernels meet in zero; an element with coefficients in `[-132, 132]`
maps to nonzero elements of both, because `a ± c b = 0` forces `q ∣ a² + b² < q`. Hence nonzero
small elements are units (`small_isUnit`), and two distinct encryption tapes with coefficients
in `[-66, 66]` differ by a unit in some component (`exists_unit_component`).

The last two results count fibres of the target outputs `[Pᵀy]₂₈₁ + D` as the key `P` and the
offset `D` vary: for two distinct tapes the pair of outputs is uniform on
`(ℤ_q²⁸¹)²` (`tail_pair_fiber`), and for one tape the output is uniform on `ℤ_q²⁸¹`
(`tail_single_fiber`).
-/

@[expose] public noncomputable section

namespace EchoOT.BatchOT.Ring512

open Polynomial Finset Cslib

/-! ### The modulus and the ring -/

/-- The modulus `q = 65437`. -/
abbrev q : ℕ := 65437

/-- `q` is prime. -/
theorem prime_q : Nat.Prime 65437 := by norm_num

instance fact_prime_q : Fact (Nat.Prime q) := ⟨prime_q⟩

/-- The ring `ℤ_q[X] / (X⁵¹² + 1)` on coefficient vectors. -/
abbrev R := Negacyclic (ZMod q) 512

/-- `R` has `q ^ 512` elements. -/
theorem card_R : Fintype.card R = q ^ 512 := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv]
  simp

/-! ### A square root of `-1` and the factorization -/

/-- A square root of `-1` modulo `q`. -/
def c : ZMod q := 572

theorem c_sq : c ^ 2 = -1 := by decide

theorem neg_c_sq : (-c) ^ 2 = -1 := by rw [neg_sq, c_sq]

theorem two_ne_zero_q : (2 : ZMod q) ≠ 0 := by decide

theorem c_ne_zero : c ≠ 0 := by decide

/-- `X⁵¹² + 1 = (X²⁵⁶ - c)(X²⁵⁶ + c)` for the square root `c` of `-1`. -/
theorem X_pow_512_add_one_eq :
    (X ^ 512 + 1 : (ZMod q)[X]) = (X ^ 256 - C c) * (X ^ 256 + C c) := by
  have h : (X ^ 256 - C c) * (X ^ 256 + C c) = (X ^ 512 - C (c ^ 2) : (ZMod q)[X]) := by
    rw [C_pow]; ring
  rw [h, c_sq, map_neg, map_one, sub_neg_eq_add]

/-- (I1) An explicit square root `c = 572` of `-1`, and the factorization of `X⁵¹² + 1`. -/
theorem exists_sqrt_neg_one : ∃ c : ZMod q, c = 572 ∧ c ^ 2 = -1 ∧
    (X ^ 512 + 1 : (ZMod q)[X]) = (X ^ 256 - C c) * (X ^ 256 + C c) :=
  ⟨c, rfl, c_sq, X_pow_512_add_one_eq⟩

/-! ### Irreducibility of `X²⁵⁶ ∓ c` -/

/-- The multiplicative order of `q` modulo `1024` is at least `256`. -/
theorem not_dvd_pow_sub_one : ∀ k < 256, 0 < k → ¬ 1024 ∣ q ^ k - 1 := by
  decide +kernel

/-- Every irreducible factor of `X²⁵⁶ - s` with `s² = -1` has degree at least `256`. -/
theorem le_natDegree_of_dvd {s : ZMod q} (hs : s ^ 2 = -1) {g : (ZMod q)[X]}
    (hg : Irreducible g) (hdvd : g ∣ X ^ 256 - C s) : 256 ≤ g.natDegree := by
  classical
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg0
  let : Fintype (AdjoinRoot g) := Module.fintypeOfFintype pb.basis
  have hcard : Fintype.card (AdjoinRoot g) = q ^ g.natDegree := by
    rw [Module.card_fintype pb.basis, ZMod.card, Fintype.card_fin]
    rfl
  have hroot : AdjoinRoot.root g ^ 256 = AdjoinRoot.of g s := by
    have h := (AdjoinRoot.mk_eq_zero (f := g)).2 hdvd
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  have hof : Function.Injective (AdjoinRoot.of g) := (AdjoinRoot.of g).injective
  have hne : AdjoinRoot.root g ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), ← map_zero (AdjoinRoot.of g)] at hroot
    have h0 : s = 0 := hof hroot.symm
    rw [h0] at hs
    exact absurd hs (by decide)
  have h512 : AdjoinRoot.root g ^ 512 = -1 := by
    rw [show 512 = 256 * 2 by rfl, pow_mul, hroot, ← map_pow, hs, map_neg, map_one]
  have hm1 : (-1 : AdjoinRoot g) ≠ 1 := by
    intro h
    have h2 : AdjoinRoot.of g 2 = AdjoinRoot.of g 0 := by
      rw [map_zero, map_ofNat]
      linear_combination -h
    exact two_ne_zero_q (hof h2)
  let u : (AdjoinRoot g)ˣ := Units.mk0 _ hne
  have hord : orderOf u = 2 ^ (9 + 1) := by
    apply orderOf_eq_prime_pow
    · intro h
      have h' := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0] at h'
      exact hm1 (h512 ▸ h')
    · ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0,
        show 2 ^ (9 + 1) = 512 * 2 by rfl, pow_mul, h512]
      norm_num
  have hdvd' : 1024 ∣ q ^ g.natDegree - 1 := by
    rw [← hcard, ← Fintype.card_units, show 1024 = 2 ^ (9 + 1) by rfl, ← hord]
    exact orderOf_dvd_card
  by_contra hlt
  exact not_dvd_pow_sub_one _ (by omega) hg.natDegree_pos hdvd'

/-- `X²⁵⁶ - s` is irreducible when `s² = -1`. -/
theorem irreducible_X_pow_sub_C {s : ZMod q} (hs : s ^ 2 = -1) :
    Irreducible (X ^ 256 - C s : (ZMod q)[X]) := by
  have hm : (X ^ 256 - C s : (ZMod q)[X]).Monic := monic_X_pow_sub_C s (by norm_num)
  have hdeg : (X ^ 256 - C s : (ZMod q)[X]).natDegree = 256 := natDegree_X_pow_sub_C s
  rw [irreducible_iff_lt_natDegree_lt hm.ne_zero
    (fun h => by have := natDegree_eq_zero_of_isUnit h; omega)]
  intro p hp hpdeg hpd
  rw [hdeg, Finset.mem_Ioc] at hpdeg
  have hpu : ¬ IsUnit p := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨g, hg, hgp⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp.ne_zero
  have h1 := le_natDegree_of_dvd hs hg (hgp.trans hpd)
  have h2 := natDegree_le_of_dvd hgp hp.ne_zero
  omega

/-- (I2) Both factors of `X⁵¹² + 1` are irreducible over `ℤ_q`. -/
theorem irreducible_factors :
    Irreducible (X ^ 256 - C c : (ZMod q)[X]) ∧ Irreducible (X ^ 256 + C c : (ZMod q)[X]) := by
  refine ⟨irreducible_X_pow_sub_C c_sq, ?_⟩
  have h := irreducible_X_pow_sub_C neg_c_sq
  rwa [map_neg, sub_neg_eq_add] at h

/-! ### Evaluating negacyclic coefficient vectors -/

section Eval

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {n : ℕ} [NeZero n]

/-- Evaluation of a coefficient vector at `r`. -/
def evalVec (r : S) (a : Fin n → A) : S := ∑ i, algebraMap A S (a i) * r ^ (i : ℕ)

/-- Column `j` of `rotMatrix a` evaluates to `r ^ j` times the evaluation of `a`. -/
theorem evalVec_rotMatrix_col (r : S) (hr : r ^ n = -1) (a : Fin n → A) (j : Fin n) :
    ∑ i, algebraMap A S (rotMatrix a i j) * r ^ (i : ℕ) = r ^ (j : ℕ) * evalVec r a := by
  rw [evalVec, Finset.mul_sum]
  symm
  rw [← (Equiv.subRight j).sum_comp]
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.subRight_apply, rotMatrix, Matrix.of_apply]
  by_cases h : (j : ℕ) ≤ i
  · simp only [h, ↓reduceDIte]
    have key : (i - j : Fin n) = ⟨i - j, by omega⟩ := Fin.ext (Fin.coe_sub_iff_le.2 h)
    rw [key]
    have e : r ^ (i : ℕ) = r ^ (j : ℕ) * r ^ ((i : ℕ) - j) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
    linear_combination (algebraMap A S (a ⟨i - j, by omega⟩)) * e
  · simp only [h, ↓reduceDIte]
    have hlt : i < j := lt_of_not_ge (by exact_mod_cast h)
    have key : (i - j : Fin n) = ⟨n + i - j, by omega⟩ := Fin.ext (Fin.coe_sub_iff_lt.2 hlt)
    rw [key, map_neg]
    have e : r ^ (j : ℕ) * r ^ (n + (i : ℕ) - j) = -r ^ (i : ℕ) := by
      rw [← pow_add, show (j : ℕ) + (n + i - j) = n + i by omega, pow_add, hr]
      ring
    linear_combination (-(algebraMap A S (a ⟨n + i - j, by omega⟩))) * e

/-- Evaluation at a root of `Xⁿ + 1` is multiplicative for negacyclic multiplication. -/
theorem evalVec_negacyclicMul (r : S) (hr : r ^ n = -1) (a b : Fin n → A) :
    evalVec r (negacyclicMul a b) = evalVec r a * evalVec r b := by
  calc evalVec r (negacyclicMul a b)
      = ∑ j, algebraMap A S (b j) * ∑ i, algebraMap A S (rotMatrix a i j) * r ^ (i : ℕ) := by
        simp only [evalVec, negacyclicMul, Matrix.mulVec, dotProduct, map_sum, map_mul,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm.trans
          (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
    _ = ∑ j, algebraMap A S (b j) * (r ^ (j : ℕ) * evalVec r a) := by
        simp only [evalVec_rotMatrix_col r hr]
    _ = evalVec r a * ∑ j, algebraMap A S (b j) * r ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = evalVec r a * evalVec r b := rfl

/-- Evaluation at a root of `Xⁿ + 1` is a ring homomorphism on `Negacyclic A n`. -/
def evalHom (r : S) (hr : r ^ n = -1) : Negacyclic A n →+* S where
  toFun a := evalVec r a.coeffs
  map_zero' := by simp [evalVec]
  map_add' a b := by simp [evalVec, add_mul, Finset.sum_add_distrib]
  map_one' := by
    simp only [evalVec, Negacyclic.coeffs_one]
    rw [Finset.sum_eq_single (⟨0, Nat.pos_of_neZero n⟩ : Fin n)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  map_mul' a b := by
    simp only [Negacyclic.coeffs_mul]
    exact evalVec_negacyclicMul r hr a.coeffs b.coeffs

theorem evalHom_apply (r : S) (hr : r ^ n = -1) (a : Negacyclic A n) :
    evalHom r hr a = evalVec r a.coeffs := rfl

end Eval

/-! ### The two evaluation maps -/

/-- The low half index `i` of `Fin 512`. -/
def lo (i : Fin 256) : Fin 512 := ⟨i, by omega⟩

/-- The high half index `i + 256` of `Fin 512`. -/
def hi (i : Fin 256) : Fin 512 := ⟨i + 256, by omega⟩

theorem sum_fin_512 {M : Type*} [AddCommMonoid M] (f : Fin 512 → M) :
    ∑ j, f j = ∑ i : Fin 256, (f (lo i) + f (hi i)) := by
  let e : Fin 256 ⊕ Fin 256 ≃ Fin 512 := finSumFinEquiv.trans (finCongr (by norm_num))
  rw [Finset.sum_add_distrib, ← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl),
    Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [e, lo]; rfl)))
    (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [e, hi]; exact Nat.add_comm 256 i)))

theorem eq_zero_of_lo_hi (x : R) (h : ∀ i, x.coeffs (lo i) = 0 ∧ x.coeffs (hi i) = 0) :
    x = 0 := by
  apply Negacyclic.coeffs_injective
  funext j
  by_cases hj : (j : ℕ) < 256
  · have : j = lo ⟨j, hj⟩ := Fin.ext rfl
    rw [this, (h _).1]; rfl
  · have : j = hi ⟨j - 256, by omega⟩ := Fin.ext (by simp [hi]; omega)
    rw [this, (h _).2]; rfl

/-- The field `ℤ_q[X] / (X²⁵⁶ - s)` (a field when `s² = -1`). -/
abbrev K (s : ZMod q) := AdjoinRoot (X ^ 256 - C s : (ZMod q)[X])

theorem root_pow_256 (s : ZMod q) :
    AdjoinRoot.root (X ^ 256 - C s : (ZMod q)[X]) ^ 256 = AdjoinRoot.of _ s := by
  have h := AdjoinRoot.mk_self (f := (X ^ 256 - C s : (ZMod q)[X]))
  conv_lhs at h => rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  exact sub_eq_zero.1 h

theorem root_pow_512 {s : ZMod q} (hs : s ^ 2 = -1) :
    AdjoinRoot.root (X ^ 256 - C s : (ZMod q)[X]) ^ 512 = -1 := by
  rw [show 512 = 256 * 2 by rfl, pow_mul, root_pow_256, ← map_pow, hs, map_neg, map_one]

/-- The ring map `R → ℤ_q[X] / (X²⁵⁶ - s)`. -/
def psi {s : ZMod q} (hs : s ^ 2 = -1) : R →+* K s := evalHom _ (root_pow_512 hs)

theorem psi_apply {s : ZMod q} (hs : s ^ 2 = -1) (x : R) :
    psi hs x = ∑ i : Fin 256, AdjoinRoot.of _ (x.coeffs (lo i) + s * x.coeffs (hi i)) *
      AdjoinRoot.root (X ^ 256 - C s : (ZMod q)[X]) ^ (i : ℕ) := by
  rw [psi, evalHom_apply, evalVec, sum_fin_512]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((lo i : Fin 512) : ℕ) = i from rfl, show ((hi i : Fin 512) : ℕ) = i + 256 from rfl,
    pow_add, root_pow_256, map_add, map_mul, ← AdjoinRoot.algebraMap_eq]
  ring

/-- The powers `1, root, …, root²⁵⁵` are linearly independent over `ℤ_q`. -/
theorem eq_zero_of_sum_root_pow (s : ZMod q) (b : Fin 256 → ZMod q)
    (h : ∑ i : Fin 256, AdjoinRoot.of (X ^ 256 - C s : (ZMod q)[X]) (b i) *
      AdjoinRoot.root (X ^ 256 - C s : (ZMod q)[X]) ^ (i : ℕ) = 0) (i : Fin 256) : b i = 0 := by
  set p : (ZMod q)[X] := ∑ i : Fin 256, C (b i) * X ^ (i : ℕ) with hp
  have hmk : AdjoinRoot.mk (X ^ 256 - C s) p = 0 := by
    rw [hp, map_sum]
    simpa only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  have hp0 : p = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 hmk) ?_
    rw [degree_X_pow_sub_C (by norm_num)]
    exact degree_sum_fin_lt b
  have hc := congrArg (fun p : (ZMod q)[X] => p.coeff i) hp0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  simpa [Fin.val_inj] using hc

theorem psi_eq_zero_iff {s : ZMod q} (hs : s ^ 2 = -1) (x : R) :
    psi hs x = 0 ↔ ∀ i, x.coeffs (lo i) + s * x.coeffs (hi i) = 0 := by
  rw [psi_apply]
  constructor
  · exact eq_zero_of_sum_root_pow s _
  · intro h
    simp [h]

/-- The two evaluation maps are jointly injective. -/
theorem eq_zero_of_psi (x : R) (hp : psi c_sq x = 0) (hm : psi neg_c_sq x = 0) : x = 0 := by
  rw [psi_eq_zero_iff] at hp hm
  refine eq_zero_of_lo_hi x fun i => ?_
  have h1 := hp i
  have h2 := hm i
  have hlo : 2 * x.coeffs (lo i) = 0 := by linear_combination h1 + h2
  have hlo' : x.coeffs (lo i) = 0 := (mul_eq_zero.1 hlo).resolve_left two_ne_zero_q
  refine ⟨hlo', ?_⟩
  rw [hlo', zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left c_ne_zero

/-- An element of `R` whose images in both fields are nonzero is a unit. -/
theorem isUnit_of_psi_ne_zero (d : R) (hp : psi c_sq d ≠ 0) (hm : psi neg_c_sq d ≠ 0) :
    IsUnit d := by
  have : Fact (Irreducible (X ^ 256 - C c : (ZMod q)[X])) := ⟨irreducible_X_pow_sub_C c_sq⟩
  have : Fact (Irreducible (X ^ 256 - C (-c) : (ZMod q)[X])) :=
    ⟨irreducible_X_pow_sub_C neg_c_sq⟩
  have inj : Function.Injective (fun e : R => d * e) := by
    intro e e' hee
    have h0 : d * (e - e') = 0 := by
      simp only at hee
      rw [mul_sub, hee, sub_self]
    have h1 := congrArg (psi c_sq) h0
    have h2 := congrArg (psi neg_c_sq) h0
    rw [map_mul, map_zero] at h1 h2
    exact sub_eq_zero.1 (eq_zero_of_psi _ ((mul_eq_zero.1 h1).resolve_left hp)
      ((mul_eq_zero.1 h2).resolve_left hm))
  obtain ⟨e, he⟩ := Finite.injective_iff_surjective.1 inj 1
  exact IsUnit.of_mul_eq_one e he

/-! ### Small elements are units -/

/-- Every coefficient of `v` is the image of an integer of absolute value at most `B`. -/
def IsSmall (B : ℕ) (v : R) : Prop := ∀ j, ∃ a : ℤ, |a| ≤ B ∧ v.coeffs j = a

/-- For integers in `[-132, 132]`, not both zero mod `q`, `a + s b ≠ 0` when `s² = -1`. -/
theorem add_mul_ne_zero {s : ZMod q} (hs : s ^ 2 = -1) {a b : ℤ} (ha : |a| ≤ 132)
    (hb : |b| ≤ 132) (hab : (a : ZMod q) ≠ 0 ∨ (b : ZMod q) ≠ 0) :
    (a : ZMod q) + s * b ≠ 0 := by
  intro h0
  have hsq : ((a ^ 2 + b ^ 2 : ℤ) : ZMod q) = 0 := by
    have : (a : ZMod q) = -(s * b) := eq_neg_of_add_eq_zero_left h0
    push_cast
    rw [this]
    linear_combination (b : ZMod q) ^ 2 * hs
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsq
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hlt : a ^ 2 + b ^ 2 < 65437 := by nlinarith
  have hz : a ^ 2 + b ^ 2 = 0 :=
    Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) hlt (by exact_mod_cast hsq)
  have ha0 : a = 0 := by nlinarith
  have hb0 : b = 0 := by nlinarith
  subst ha0 hb0
  simp at hab

theorem psi_ne_zero {s : ZMod q} (hs : s ^ 2 = -1) {d : R} (hd : d ≠ 0)
    (hsmall : IsSmall 132 d) : psi hs d ≠ 0 := by
  rw [Ne, psi_eq_zero_iff]
  intro h
  apply hd
  refine eq_zero_of_lo_hi d fun i => ?_
  by_contra hne
  obtain ⟨a, ha, hda⟩ := hsmall (lo i)
  obtain ⟨b, hb, hdb⟩ := hsmall (hi i)
  have hi := h i
  rw [hda, hdb] at hi hne
  rw [not_and_or] at hne
  exact add_mul_ne_zero hs (by exact_mod_cast ha) (by exact_mod_cast hb) hne hi

/-- (I3) A nonzero element of `R` whose coefficients are images of integers in `[-132, 132]`
is a unit. -/
theorem small_isUnit {d : R} (hd : d ≠ 0) (hsmall : IsSmall 132 d) : IsUnit d :=
  isUnit_of_psi_ne_zero d (psi_ne_zero c_sq hd hsmall) (psi_ne_zero neg_c_sq hd hsmall)

/-- (I4) Distinct tapes with coefficients in `[-66, 66]` differ by a unit in some component. -/
theorem exists_unit_component {y y' : Fin 3 → R} (hy : ∀ i, IsSmall 66 (y i))
    (hy' : ∀ i, IsSmall 66 (y' i)) (hne : y ≠ y') : ∃ i, IsUnit (y i - y' i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨i, small_isUnit (sub_ne_zero.2 hi) fun j => ?_⟩
  obtain ⟨a, ha, hya⟩ := hy i j
  obtain ⟨a', ha', hya'⟩ := hy' i j
  refine ⟨a - a', ?_, ?_⟩
  · have := abs_sub a a'
    push_cast at ha ha' ⊢
    linarith
  · rw [Negacyclic.coeffs_sub, Pi.sub_apply, hya, hya']
    push_cast; rfl

/-! ### Fibres of the target outputs -/

/-- Coefficients `0, …, 280` of an element of `R`. -/
def tail (v : R) : Fin 281 → ZMod q := fun j => v.coeffs (Fin.castLE (by norm_num) j)

theorem tail_zero : tail 0 = 0 := rfl

theorem tail_add (u v : R) : tail (u + v) = tail u + tail v := rfl

theorem tail_sub (u v : R) : tail (u - v) = tail u - tail v := rfl

/-- The inner product `Pᵀy = ∑ i, P i * y i`. -/
def inner (P y : Fin 3 → R) : R := ∑ i, P i * y i

theorem inner_add_left (P P' y : Fin 3 → R) : inner (P + P') y = inner P y + inner P' y := by
  simp [inner, add_mul, Finset.sum_add_distrib]

theorem inner_single (i : Fin 3) (r : R) (y : Fin 3 → R) :
    inner (Pi.single i r) y = r * y i := by
  simp [inner, Pi.single_apply]

/-- The pair of target outputs `([Pᵀy]₂₈₁ + D, [Pᵀy']₂₈₁ + D)`. -/
def pairMap (y y' : Fin 3 → R) (pd : (Fin 3 → R) × (Fin 281 → ZMod q)) :
    (Fin 281 → ZMod q) × (Fin 281 → ZMod q) :=
  (tail (inner pd.1 y) + pd.2, tail (inner pd.1 y') + pd.2)

/-- The single target output `[Pᵀy]₂₈₁ + D`. -/
def singleMap (y : Fin 3 → R) (pd : (Fin 3 → R) × (Fin 281 → ZMod q)) : Fin 281 → ZMod q :=
  tail (inner pd.1 y) + pd.2

/-- `pairMap` as an additive homomorphism. -/
def pairHom (y y' : Fin 3 → R) :
    (Fin 3 → R) × (Fin 281 → ZMod q) →+ (Fin 281 → ZMod q) × (Fin 281 → ZMod q) :=
  AddMonoidHom.mk' (pairMap y y') fun a b => by
    simp only [pairMap, Prod.fst_add, Prod.snd_add, inner_add_left, tail_add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

/-- `singleMap` as an additive homomorphism. -/
def singleHom (y : Fin 3 → R) :
    (Fin 3 → R) × (Fin 281 → ZMod q) →+ (Fin 281 → ZMod q) :=
  AddMonoidHom.mk' (singleMap y) fun a b => by
    simp only [singleMap, Prod.fst_add, Prod.snd_add, inner_add_left, tail_add]
    abel

/-- Every fibre of a surjective additive homomorphism of finite groups has size
`card G / card H`. -/
theorem card_fiber_mul_card {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (h : H) :
    (univ.filter fun g => f g = h).card * Fintype.card H = Fintype.card G := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := univ)
    (f := f) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl
    (fun h' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf h') (hf h)),
    sum_const, card_univ, smul_eq_mul, mul_comm]

/-- (I5) For distinct small tapes, `(P, D) ↦ ([Pᵀy]₂₈₁ + D, [Pᵀy']₂₈₁ + D)` has all fibres of
size `card(domain) / q ^ 562`. -/
theorem tail_pair_fiber {y y' : Fin 3 → R} (hy : ∀ i, IsSmall 66 (y i))
    (hy' : ∀ i, IsSmall 66 (y' i)) (hne : y ≠ y') (z z' : Fin 281 → ZMod q) :
    (univ.filter fun pd => pairMap y y' pd = (z, z')).card * q ^ 562 =
      Fintype.card ((Fin 3 → R) × (Fin 281 → ZMod q)) := by
  have hsurj : Function.Surjective (pairHom y y') := by
    rintro ⟨z, z'⟩
    obtain ⟨i, u, hu⟩ := exists_unit_component hy hy' hne
    let w : R := Negacyclic.ofCoeffs fun j =>
      if h : (j : ℕ) < 281 then (z - z') ⟨j, h⟩ else 0
    have hw : tail w = z - z' := by
      funext j
      simp [w, tail, j.isLt]
    let P : Fin 3 → R := Pi.single i (w * ↑u⁻¹)
    have hP : inner P y - inner P y' = w := by
      rw [inner_single, inner_single, ← mul_sub, ← hu, mul_assoc, Units.inv_mul, mul_one]
    refine ⟨(P, z - tail (inner P y)), ?_⟩
    change pairMap y y' _ = _
    simp only [pairMap, Prod.mk.injEq]
    refine ⟨by abel, ?_⟩
    have := congrArg tail hP
    rw [tail_sub, hw] at this
    rw [← sub_eq_zero]
    calc tail (inner P y') + (z - tail (inner P y)) - z'
        = (z - z') - (tail (inner P y) - tail (inner P y')) := by abel
      _ = 0 := by rw [this, sub_self]
  have h := card_fiber_mul_card (pairHom y y') hsurj (z, z')
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
  exact h

/-- (I6) For any tape `y`, `(P, D) ↦ [Pᵀy]₂₈₁ + D` has all fibres of size
`card(domain) / q ^ 281`. -/
theorem tail_single_fiber (y : Fin 3 → R) (z : Fin 281 → ZMod q) :
    (univ.filter fun pd => singleMap y pd = z).card * q ^ 281 =
      Fintype.card ((Fin 3 → R) × (Fin 281 → ZMod q)) := by
  have hsurj : Function.Surjective (singleHom y) := fun z =>
    ⟨(0, z), by change singleMap y _ = _; simp [singleMap, inner, tail_zero]⟩
  have h := card_fiber_mul_card (singleHom y) hsurj z
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact h

end EchoOT.BatchOT.Ring512
