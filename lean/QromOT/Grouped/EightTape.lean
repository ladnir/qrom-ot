module

public import QromOT.Grouped.EightMoment

/-! # Collision probability of the one-head sender tape

A coefficient is the difference of two independent uniforms on [0,102].
We count the fibers of subtraction and then tensor the result over the
three polynomials. The rounding tape contributes no entropy to this bound.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Tape
open Cslib.Probability.PMF Finset
open scoped BigOperators

abbrev DrawPair := Fin 103 × Fin 103
abbrev Delta := Fin 103 ⊕ Fin 102

def diff (p : DrawPair) : Delta :=
  if h : p.2.val ≤ p.1.val then .inl ⟨p.1.val - p.2.val, by omega⟩
  else .inr ⟨p.2.val - p.1.val - 1, by omega⟩

def weight : Delta → ℕ
  | .inl i => 103 - i.val
  | .inr i => 102 - i.val

def modQ : Delta → ZMod 21613
  | .inl i => i.val
  | .inr i => ↑(21612 - i.val : ℕ)

theorem modQ_injective : Function.Injective modQ := by
  rintro (i|i) (j|j) h <;>
    simp only [modQ, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : i.val < 21613),
      Nat.mod_eq_of_lt (by omega : j.val < 21613),
      Nat.mod_eq_of_lt (by omega : 21612 - i.val < 21613),
      Nat.mod_eq_of_lt (by omega : 21612 - j.val < 21613)] at h <;>
    first | omega | exact congrArg _ (Fin.ext (by omega))

theorem residue (p : DrawPair) : modQ (diff p) =
    (p.1.val : ZMod 21613) - p.2.val := by
  unfold diff
  split
  · exact Nat.cast_sub (by omega)
  · simp only [modQ]
    rw [show 21612 - (p.2.val - p.1.val - 1) = 21613 - p.2.val + p.1.val by omega,
      Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self]
    abel

theorem fiber (d : Delta) : (univ.filter fun p => d = diff p).card = weight d := by
  rw [← Fintype.card_subtype]
  let e : {p : DrawPair // d = diff p} ≃ Fin (weight d) := by
    cases d with
    | inl i =>
      have eq (p : DrawPair) : Sum.inl i = diff p ↔ p.1.val = p.2.val + i.val := by
        unfold diff; split <;> simp [Fin.ext_iff] <;> omega
      refine ⟨fun p => ⟨p.val.2.val, by have := (eq _).mp p.property; simp [weight]; omega⟩,
        fun j => ⟨(⟨j.val + i.val,by have h := j.isLt; simp [weight] at h; omega⟩,
          ⟨j.val,by have h := j.isLt; simp [weight] at h; omega⟩),(eq _).mpr rfl⟩, ?_, fun _ => rfl⟩
      intro p
      exact Subtype.ext (Prod.ext (Fin.ext ((eq _).mp p.property).symm) rfl)
    | inr i =>
      have eq (p : DrawPair) : Sum.inr i = diff p ↔ p.2.val = p.1.val + i.val + 1 := by
        unfold diff; split <;> simp [Fin.ext_iff] <;> omega
      refine ⟨fun p => ⟨p.val.1.val, by have := (eq _).mp p.property; simp [weight]; omega⟩,
        fun j => ⟨(⟨j.val,by have h := j.isLt; simp [weight] at h; omega⟩,
          ⟨j.val + i.val + 1,by have h := j.isLt; simp [weight] at h; omega⟩),(eq _).mpr rfl⟩, ?_, fun _ => rfl⟩
      intro p
      exact Subtype.ext (Prod.ext rfl (Fin.ext ((eq _).mp p.property).symm))
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

def signed := (uniformOfFintype DrawPair).map diff

theorem signed_mass (d : Delta) : (signed d).toReal = (weight d : ℝ) * (103^2:ℝ)⁻¹ := by
  rw [signed,map_apply_toReal,← sum_filter]
  simp only [uniformOfFintype_apply, sum_const, fiber, nsmul_eq_mul]
  norm_num [DrawPair]

private theorem squares (n : ℕ) :
    ∑ i : Fin n, (((n - i.val : ℕ) : ℝ))^2 = (n:ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub,ih]
    push_cast
    ring

theorem one : collisionProbability signed = (2*103^2+1 : ℝ)/(3*103^3) := by
  rw [collisionProbability_eq_sum]
  simp only [signed_mass, mul_pow, ← sum_mul, Fintype.sum_sum_type,weight,squares]
  norm_num

def law := Cslib.Probability.PMF.pi (α := fun _ : Fin 1536 => ZMod 21613)
  (fun _ => signed.map modQ)

theorem collision : collisionProbability law = ((2*103^2+1 : ℝ)/(3*103^3))^1536 := by
  rw [← one, ← collisionProbability_map_of_injective signed modQ modQ_injective]
  rw [collisionProbability_eq_sum,collisionProbability_eq_sum]
  unfold law
  simp only [pi_apply,ENNReal.toReal_prod, ← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin 1536) (x : ZMod 21613) =>
    ((signed.map modQ) x).toReal ^ 2)]
  simp

end QromOT.BatchOT.Grouped.Eight.Tape
