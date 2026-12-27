module

public import QromOT.Concrete.Ring512

/-!
# The two degree-256 residue fields of the eight-way encryption ring

Specialize the degree argument in Concrete.Compact.Ring at 21613. Here
nonzero differences need not be units. The two projections are used both
to test surjectivity and to count the exceptional matrix event.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped.Eight.Ring

open Polynomial Finset Cslib
open Ring512 (evalHom evalHom_apply evalVec sum_fin_512 lo hi)

/-- The modulus `q = 21613`. -/
abbrev q : ℕ := 21613

/-- `q` is prime. -/
theorem prime_q : Nat.Prime 21613 := by norm_num

instance fact_prime_q : Fact (Nat.Prime q) := ⟨prime_q⟩

/-- The ring `ℤ_q[X] / (X⁵¹² + 1)` on coefficient vectors. -/
abbrev R := Negacyclic (ZMod q) 512

/-- `R` has `q ^ 512` elements. -/
theorem card_R : Fintype.card R = q ^ 512 := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv]
  simp

/-! ### A square root of `-1` and the factorization -/

/-- A square root of `-1` modulo `q`. -/
def c : ZMod q := 10733

theorem c_sq : c ^ 2 = -1 := by decide

theorem neg_c_sq : (-c) ^ 2 = -1 := by rw [neg_sq, c_sq]

theorem two_ne_zero_q : (2 : ZMod q) ≠ 0 := by decide

theorem c_ne_zero : c ≠ 0 := by decide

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

/-- Three ring coefficients of the key interact with the three tape polynomials. -/
abbrev Triple := Fin 3 → R

def inner (p d : Triple) := ∑ i, p i * d i

def Vanishes {s : ZMod q} (hs : s^2 = -1) (d : Triple) := ∀ i, psi hs (d i) = 0

def Bad (d : Triple) := Vanishes c_sq d ∨ Vanishes neg_c_sq d

set_option maxRecDepth 4000 in
theorem detects (d : Triple) (h : ¬ Bad d) :
    Function.Surjective (fun p => inner p d) := by
  have : Fact (Irreducible (X ^ 256 - C c : (ZMod q)[X])) := ⟨irreducible_X_pow_sub_C c_sq⟩
  have : Fact (Irreducible (X ^ 256 - C (-c) : (ZMod q)[X])) :=
    ⟨irreducible_X_pow_sub_C neg_c_sq⟩
  obtain ⟨i,hi⟩ := not_forall.mp (not_or.mp h).1
  obtain ⟨j,hj⟩ := not_forall.mp (not_or.mp h).2
  have unit : ∃ p, IsUnit (inner p d) := by
    have aux (v : R) (ha : psi c_sq v ≠ 0) (hb : psi neg_c_sq v ≠ 0) : IsUnit v := by
      have hv : Function.Injective (fun e : R => v * e) := by
        intro e e' he
        have h0 : v * (e - e') = 0 := by rw [mul_sub,sub_eq_zero]; exact he
        have h₁ := congrArg (psi c_sq) h0
        have h₂ := congrArg (psi neg_c_sq) h0
        rw [map_mul,map_zero] at h₁ h₂
        exact sub_eq_zero.mp (eq_zero_of_psi _ ((mul_eq_zero.mp h₁).resolve_left ha)
          ((mul_eq_zero.mp h₂).resolve_left hb))
      obtain ⟨z,hz⟩ := Finite.injective_iff_surjective.mp hv 1
      exact IsUnit.of_mul_eq_one z hz
    have e (i : Fin 3) : inner (Pi.single i 1) d = d i := by simp [inner, Pi.single_apply]
    by_cases a : psi neg_c_sq (d i) = 0
    · by_cases b : psi c_sq (d j) = 0
      · refine ⟨Pi.single i 1 + Pi.single j 1, ?_⟩
        rw [show inner (Pi.single i 1 + Pi.single j 1) d = d i + d j from by
          rw [← e i, ← e j]; simp [inner,add_mul,sum_add_distrib]]
        exact aux (d i + d j) (by rw [map_add,b,add_zero]; exact hi)
          (by rw [map_add,a,zero_add]; exact hj)
      exact ⟨Pi.single j 1, by rw [e]; exact aux _ b hj⟩
    exact ⟨Pi.single i 1, by rw [e]; exact aux _ hi a⟩
  obtain ⟨p,w,hw⟩ := unit
  intro y
  refine ⟨fun i => y * ↑w⁻¹ * p i, ?_⟩
  change (∑ i, y * ↑w⁻¹ * p i * d i) = y
  simp only [mul_assoc, ← mul_sum]
  change y * (↑w⁻¹ * inner p d) = y
  rw [← hw,Units.inv_mul,mul_one]

end QromOT.BatchOT.Grouped.Eight.Ring
