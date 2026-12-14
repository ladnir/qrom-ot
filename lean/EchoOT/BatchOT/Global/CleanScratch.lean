import EchoOT.BatchOT.Global.MixedRouting
import EchoOT.BatchOT.Global.PhysicalAction

/-! # Normalized clean scratch for a public query -/

noncomputable section
namespace EchoOT.BatchOT.Global.CleanScratch
open Cslib Cslib.Quantum EchoOT.BatchOTq SessionRouting PhysicalRouting Matrix
open Finset

variable {Phys Pub : Type} [Fintype Phys] [Fintype Pub] [DecidableEq Pub]

omit [Fintype Pub] in
/-- Each column of a weighted coordinate embedding is normalized by its own fiber.
Distinct public outputs have disjoint physical supports. -/
theorem embedding_isometry (read : Phys → Pub) (weight : Phys → ℂ)
    (norm : ∀ u : Pub, (∑ x : Phys, if read x = u then star (weight x) * weight x else 0) = 1) :
    (MixedRouting.embedding read weight)ᴴ * MixedRouting.embedding read weight = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases e : i = j
  · subst j
    rw [Matrix.one_apply_eq, ← norm i]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : read x = i <;> simp [MixedRouting.embedding, h]
  · rw [Matrix.one_apply_ne e]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : read x = i
    · simp [MixedRouting.embedding, h, e]
    · simp [MixedRouting.embedding, h]

variable {P : Params} {a b : ℕ} {Ref : Type}

/-- The public basis and reference coordinates of the physical register. -/
def readPublic (z : Word (width P a b) × Ref) : Word (a+b) × Ref :=
  (publicWord (wireBasis z.1), z.2)

/-- On a clean fiber the answer-scratch bits are free. The input scratch, public
bits and reference are fixed. -/
def cleanFiber (u : Word (a+b) × Ref) :
    {z : Word (width P a b) × Ref // readPublic z = u ∧
      ∀ h : HashPort, xorInput (scratchWord h (wireBasis z.1)) = 0} ≃
    ((h : HashPort) → Word (h.outputBits P)) where
  toFun z h := xorOutput (scratchWord h (wireBasis z.val.1))
  invFun y := ⟨(numberBasis (Sum.elim (fun s => Fin.append 0 (y s.1) s.2) u.1), u.2), by
    constructor
    · apply Prod.ext
      · change publicWord (wireBasis (numberBasis _)) = u.1
        rw [wireBasis_numberBasis]
        rfl
      · rfl
    · intro h
      rw [wireBasis_numberBasis]
      change xorInput (Fin.append 0 (y h)) = 0
      exact xorInput_append _ _⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · rw [← numberBasis_wireBasis z.val.1]
      apply congrArg numberBasis
      apply basis_ext
      · exact (congrArg Prod.fst z.property.1).symm
      · intro h
        change Fin.append 0 (xorOutput (scratchWord h (wireBasis z.val.1))) =
          scratchWord h (wireBasis z.val.1)
        rw [← z.property.2 h, append_xorInput_xorOutput]
    · exact (congrArg Prod.snd z.property.1).symm
  right_inv := by
    intro y
    funext h
    change xorOutput (scratchWord h (wireBasis (numberBasis _))) = y h
    rw [wireBasis_numberBasis]
    change xorOutput (Fin.append 0 (y h)) = y h
    exact xorOutput_append _ _

open scoped Classical in
theorem cleanFiber_card [Fintype Ref] [DecidableEq Ref] (u : Word (a+b) × Ref) :
    Fintype.card {z : Word (width P a b) × Ref // readPublic z = u ∧
      ∀ h : HashPort, xorInput (scratchWord h (wireBasis z.1)) = 0} =
      2 ^ (∑ h : HashPort, h.outputBits P) := by
  classical
  rw [Fintype.card_congr (cleanFiber (P := P) u), Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  simp

private theorem normalizedScalar (n : ℕ) :
    (2 : ℂ)^n * (star (↑((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℝ) : ℂ) *
      (↑((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℝ) : ℂ)) = 1 := by
  rw [Complex.star_def, Complex.conj_ofReal]
  have hpos : 0 < Real.sqrt ((2 : ℝ)^n) := Real.sqrt_pos.2 (by positivity)
  have hsq : (Real.sqrt ((2 : ℝ)^n))^2 = (2 : ℝ)^n := Real.sq_sqrt (by positivity)
  have h : (2 : ℝ)^n * ((Real.sqrt ((2 : ℝ)^n))⁻¹ * (Real.sqrt ((2 : ℝ)^n))⁻¹) = 1 := by
    nth_rw 1 [← hsq]
    rw [pow_two, mul_mul_mul_comm, mul_inv_cancel₀ hpos.ne', mul_one]
  exact_mod_cast h

open scoped Classical in
private theorem normalizedWeight [Fintype Ref] [DecidableEq Ref] (u : Word (a+b) × Ref) :
    let weight (z : Word (width P a b) × Ref) : ℂ := PhysicalAction.scratchAmplitude (wireBasis z.1)
    (∑ z : Word (width P a b) × Ref, if readPublic z = u then star (weight z) * weight z else 0)
      = 1 := by
  classical
  dsimp only
  let n := ∑ h : HashPort, h.outputBits P
  let c : ℂ := ↑((Real.sqrt (2 ^ n))⁻¹ : ℝ)
  let valid (z : Word (width P a b) × Ref) : Prop :=
    readPublic z = u ∧ ∀ h : HashPort, xorInput (scratchWord h (wireBasis z.1)) = 0
  calc
    _ = ∑ z : Word (width P a b) × Ref, if valid z then star c * c else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : readPublic z = u <;>
        by_cases h' : ∀ h : HashPort, xorInput (scratchWord h (wireBasis z.1)) = 0 <;>
        simp [valid, c, n, h, h', PhysicalAction.scratchAmplitude, PhysicalAction.clean]
    _ = ∑ _ : {z // valid z}, star c * c := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) (fun _ => star c * c)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have count : Fintype.card {z // valid z} = 2 ^ n := cleanFiber_card (P := P) u
      rw [count, Nat.cast_pow, Nat.cast_ofNat]
      exact normalizedScalar n

/-- Matrix that attaches clean scratch to a state on the public register and reference. -/
def encode (P : Params) (a b : ℕ) (Ref : Type) [DecidableEq Ref] :
    Matrix (Word (width P a b) × Ref) (Word (a+b) × Ref) ℂ :=
  MixedRouting.embedding readPublic (fun z => PhysicalAction.scratchAmplitude (wireBasis z.1))

theorem encode_mulVec (P : Params) (a b : ℕ) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (ψ : Word (a+b) × Ref → ℂ) :
    encode P a b Ref *ᵥ ψ = PhysicalAction.prepare (P := P) ψ := by
  exact MixedRouting.embedding_mulVec readPublic _ ψ

/-- Preparing the clean scratch is an isometry for the whole public register and reference.
It can therefore be applied to every density matrix on that register. -/
theorem encode_isometry (P : Params) (a b : ℕ) (Ref : Type) [Fintype Ref] [DecidableEq Ref] :
    (encode P a b Ref)ᴴ * encode P a b Ref = 1 := by
  classical
  apply embedding_isometry
  intro u
  simpa only [PhysicalAction.scratchAmplitude, PhysicalAction.clean] using
    normalizedWeight (P := P) u

end EchoOT.BatchOT.Global.CleanScratch
