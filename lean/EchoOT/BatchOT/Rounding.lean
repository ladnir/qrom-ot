module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Balanced randomized rounding is exactly uniform on uniform input

For `z : ZMod q` with canonical representative `z̄ = z.val ∈ [0, q)` and a coin `j : Fin M`
standing for `J = j - M/2 ∈ [-M/2, M/2)`, the rounding is

  `Q M z j = ⌊(M z̄ + J + (q - 1) / 2) / q⌋ mod M`.

The map `(z̄, j) ↦ M z̄ + j` is a bijection onto `[0, M q)`, and every window of `M q`
consecutive integers meets each bin of `⌊· / q⌋ mod M` exactly `q` times. So a uniform input
with a uniform coin gives an exactly uniform bin (`Q_uniform`), also after a fixed shift
(`Q_uniform_shift`), coordinatewise (`Qvec_uniform`) and for two independent inputs
(`Qvec_pair_uniform`). No parity condition on `q` or `M` is needed.
-/

@[expose] public section

namespace EchoOT.BatchOT.Rounding

open Finset

/-- Balanced randomized rounding of `z : ZMod q` to `M` bins with coin `j`, `J = j - M/2`. -/
def Q {q : ℕ} (M : ℕ) (z : ZMod q) (j : Fin M) : ZMod M :=
  (((M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ)) / q : ℤ)

/-- Coordinatewise rounding with independent coins. -/
def Qvec {q d : ℕ} (M : ℕ) (z : Fin d → ZMod q) (j : Fin d → Fin M) : Fin d → ZMod M :=
  fun i => Q M (z i) (j i)

variable {q M d : ℕ}

/-- The rounded bin together with the residue of the rounding input mod `q`. -/
def binRes (M : ℕ) (p : ZMod q × Fin M) : ZMod M × ZMod q :=
  (Q M p.1 p.2,
    (((M : ℤ) * p.1.val + ((p.2 : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ) : ℤ) : ZMod q))

lemma binRes_injective [NeZero q] [NeZero M] : Function.Injective (binRes (q := q) M) := by
  rintro ⟨z, j⟩ ⟨z', j'⟩ h
  simp only [binRes, Q, Prod.mk.injEq] at h
  obtain ⟨hQ, hr⟩ := h
  set c : ℤ := ((q - 1) / 2 : ℕ) - (M / 2 : ℕ)
  set m : ℤ := (M : ℤ) * z.val + j.val
  set m' : ℤ := (M : ℤ) * z'.val + j'.val
  have ea : (M : ℤ) * z.val + ((j : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ) = m + c := by
    simp only [m, c]; ring
  have ea' : (M : ℤ) * z'.val + ((j' : ℤ) - (M / 2 : ℕ)) + ((q - 1) / 2 : ℕ) = m' + c := by
    simp only [m', c]; ring
  rw [ea, ea'] at hQ hr
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hQ hr
  set a := m + c
  set a' := m' + c
  have hmod : a % q = a' % q := Int.modEq_iff_dvd.mpr hr
  have hdiv : (M : ℤ) * q ∣ a' - a := by
    obtain ⟨t, ht⟩ := hQ
    refine ⟨t, ?_⟩
    have h1 := Int.mul_ediv_add_emod a q
    have h2 := Int.mul_ediv_add_emod a' q
    calc a' - a = q * (a' / q - a / q) := by linear_combination h1 - h2 - hmod
      _ = (M : ℤ) * q * t := by rw [ht]; ring
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have bnd : ∀ (z : ZMod q) (j : Fin M), (M : ℤ) * z.val + j.val + 1 ≤ M * q := by
    intro z j
    have hz : z.val + 1 ≤ q := ZMod.val_lt z
    have hj : j.val + 1 ≤ M := j.isLt
    have : M * z.val + j.val + 1 ≤ M * q :=
      calc M * z.val + j.val + 1 ≤ M * z.val + M := by omega
        _ = M * (z.val + 1) := by ring
        _ ≤ M * q := Nat.mul_le_mul_left M hz
    exact_mod_cast this
  have hb := bnd z j
  have hb' := bnd z' j'
  have hlt : |a' - a| < (M : ℤ) * q := by
    rw [abs_lt]
    constructor <;> simp only [a, a', m, m'] <;> nlinarith [Nat.zero_le (z.val), Nat.zero_le j.val,
      Nat.zero_le z'.val, Nat.zero_le j'.val]
  have h0 := Int.eq_zero_of_abs_lt_dvd hdiv hlt
  have heq : M * z.val + j.val = M * z'.val + j'.val := by
    have : m = m' := by simp only [a, a'] at h0; linarith
    simp only [m, m'] at this
    exact_mod_cast this
  have hz : z.val = z'.val := by
    have := congrArg (· / M) heq
    simpa [Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt] using this
  have hj : j.val = j'.val := by
    have := congrArg (· % M) heq
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] using this
  rw [ZMod.val_injective q hz, Fin.ext hj]

lemma binRes_bijective [NeZero q] [NeZero M] : Function.Bijective (binRes (q := q) M) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨binRes_injective, by simp [ZMod.card, mul_comm]⟩

/-- **(R1)** A uniform input with a uniform coin lands in each bin exactly `q` times. -/
theorem Q_uniform [NeZero q] [NeZero M] (b : ZMod M) :
    #{p : ZMod q × Fin M | Q M p.1 p.2 = b} = q := by
  rw [card_equiv (Equiv.ofBijective _ binRes_bijective)
    (t := ({b} : Finset (ZMod M)) ×ˢ (univ : Finset (ZMod q)))]
  · simp [ZMod.card]
  · intro p
    simp [binRes, eq_comm]

/-- **(R2)** The same after a fixed translation of the input. -/
theorem Q_uniform_shift [NeZero q] [NeZero M] (c : ZMod q) (b : ZMod M) :
    #{p : ZMod q × Fin M | Q M (p.1 + c) p.2 = b} = q := by
  refine (card_equiv ((Equiv.addRight c).prodCongr (Equiv.refl _)) fun p => ?_).trans
    (Q_uniform (q := q) b)
  simp

/-- **(R3), shifted form.** Coordinatewise rounding of a uniform vector plus a fixed shift,
with independent coins, hits every bin vector exactly `q ^ d` times. -/
theorem Qvec_uniform_shift [NeZero q] [NeZero M] (c : Fin d → ZMod q) (b : Fin d → ZMod M) :
    #{p : (Fin d → ZMod q) × (Fin d → Fin M) | Qvec M (p.1 + c) p.2 = b} = q ^ d := by
  rw [card_equiv (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => ZMod q) (fun _ => Fin M)).symm
    (t := Fintype.piFinset fun i => {x : ZMod q × Fin M | Q M (x.1 + c i) x.2 = b i})]
  · simp [Q_uniform_shift]
  · intro p
    simp [Qvec, funext_iff, Fintype.mem_piFinset, Equiv.arrowProdEquivProdArrow]

/-- **(R3)** Coordinatewise rounding of a uniform vector with independent coins hits every bin
vector exactly `q ^ d` times. -/
theorem Qvec_uniform [NeZero q] [NeZero M] (b : Fin d → ZMod M) :
    #{p : (Fin d → ZMod q) × (Fin d → Fin M) | Qvec M p.1 p.2 = b} = q ^ d := by
  simpa using Qvec_uniform_shift (q := q) (M := M) 0 b

/-- **(R4), shifted form.** Two independent uniform inputs, each plus a fixed shift, with
independent coins, give every pair of bin vectors exactly `q ^ (2 d)` times. -/
theorem Qvec_pair_uniform_shift [NeZero q] [NeZero M] (c c' : Fin d → ZMod q)
    (b b' : Fin d → ZMod M) :
    #{p : ((Fin d → ZMod q) × (Fin d → ZMod q)) × ((Fin d → Fin M) × (Fin d → Fin M)) |
        Qvec M (p.1.1 + c) p.2.1 = b ∧ Qvec M (p.1.2 + c') p.2.2 = b'} = q ^ (2 * d) := by
  rw [card_equiv (Equiv.prodProdProdComm _ _ _ _)
    (t := (univ.filter fun p : (Fin d → ZMod q) × (Fin d → Fin M) => Qvec M (p.1 + c) p.2 = b) ×ˢ
      (univ.filter fun p : (Fin d → ZMod q) × (Fin d → Fin M) => Qvec M (p.1 + c') p.2 = b'))]
  · rw [card_product, Qvec_uniform_shift, Qvec_uniform_shift, two_mul, pow_add]
  · intro p
    simp [Equiv.prodProdProdComm]

/-- **(R4)** Two independent uniform inputs with independent coins give every pair of bin
vectors exactly `q ^ (2 d)` times. -/
theorem Qvec_pair_uniform [NeZero q] [NeZero M] (b b' : Fin d → ZMod M) :
    #{p : ((Fin d → ZMod q) × (Fin d → ZMod q)) × ((Fin d → Fin M) × (Fin d → Fin M)) |
        Qvec M p.1.1 p.2.1 = b ∧ Qvec M p.1.2 p.2.2 = b'} = q ^ (2 * d) := by
  simpa using Qvec_pair_uniform_shift (q := q) (M := M) 0 0 b b'

end EchoOT.BatchOT.Rounding
