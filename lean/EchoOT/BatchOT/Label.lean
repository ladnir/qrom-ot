module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Labels of the batch oblivious transfer

Labels live in an `𝔽₂`-vector space `L` with a public linear bit `π : L → 𝔽₂`.
The sender's global difference `Δ` has `π Δ = 1`, so a label `z` and its
partner `z + Δ` have different public bits. `lam π Δ v z` is the label of the
pair `{z, z + Δ}` whose public bit is `v`.

A check combines labels with a binary column `a`. This file proves the
algebra used by an honest run: the receiver's combined label is the zero-branch
combination shifted by `⟨a, b⟩ • Δ`, the sender's tag for the public slot is
computed on the receiver's label, and the output pad cancels. It also records
how the combined label moves when the choice vector is shifted, for a sender
whose rows may use different differences.
-/

@[expose] public section

namespace EchoOT.BatchOT

open Finset

section ZModTwo

/-- In `𝔽₂` every element is `0` or `1`. -/
theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod2_cases x).resolve_left h

theorem zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by
  decide

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]

/-- Every vector over `𝔽₂` is its own negative. -/
theorem add_self_eq_zero_of_zmod2 (z : L) : z + z = 0 := by
  rw [← two_smul (ZMod 2) z, show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem eq_of_add_eq_zero_of_zmod2 {y z : L} (h : y + z = 0) : y = z := by
  have := congrArg (· + z) h
  simpa [add_assoc, add_self_eq_zero_of_zmod2] using this

end ZModTwo

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] (π : L →ₗ[ZMod 2] ZMod 2)
variable {ι : Type*} [Fintype ι]

/-- The label in public slot `v` of the pair `{z, z + Δ}`. -/
def lam (Δ : L) (v : ZMod 2) (z : L) : L := z + (v + π z) • Δ

/-- A binary combination of labels. -/
def mix (a : ι → ZMod 2) (c : ι → L) : L := ∑ i, a i • c i

/-- The inner product of two binary vectors. -/
def dot (a b : ι → ZMod 2) : ZMod 2 := ∑ i, a i * b i

/-- The labels held by a receiver with raw choice `b`, when row `i` has
zero-branch label `c0 i` and difference `D i`. -/
def eff (c0 D : ι → L) (b : ι → ZMod 2) : ι → L := fun i => c0 i + b i • D i

/-- The concrete label space: 272-bit strings. -/
abbrev Label := Fin 272 → ZMod 2

/-- The public bit of a concrete label: its first coordinate. -/
def pi0 : Label →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0

theorem dot_add (a b w : ι → ZMod 2) : dot a (b + w) = dot a b + dot a w := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_smul (a w : ι → ZMod 2) (c : ZMod 2) : dot a (c • w) = c * dot a w := by
  simp [dot, mul_sum, mul_left_comm]

@[simp] theorem dot_zero (a : ι → ZMod 2) : dot a 0 = 0 := by
  simp [dot]

/-- (L1) The label in slot `v` has public bit `v`. -/
theorem pi_lam {Δ : L} (hΔ : π Δ = 1) (v : ZMod 2) (z : L) : π (lam π Δ v z) = v := by
  simp only [lam, map_add, map_smul, hΔ, smul_eq_mul, mul_one]
  rw [add_left_comm, zmod2_add_self, add_zero]

/-- (L2) Combining the receiver's labels shifts the zero-branch combination by
`⟨a, b⟩ • Δ`. -/
theorem mix_eff_const (a : ι → ZMod 2) (r : ι → L) (Δ : L) (b : ι → ZMod 2) :
    mix a (eff r (fun _ => Δ) b) = mix a r + dot a b • Δ := by
  simp [mix, eff, dot, smul_add, sum_add_distrib, sum_smul, smul_smul]

/-- The slot of `z + c • Δ` recovers exactly that label from `z`. -/
theorem lam_pi_add_smul {Δ : L} (hΔ : π Δ = 1) (z : L) (c : ZMod 2) :
    lam π Δ (π (z + c • Δ)) z = z + c • Δ := by
  simp only [lam, map_add, map_smul, hΔ, smul_eq_mul, mul_one]
  rw [add_right_comm, zmod2_add_self, zero_add]

/-- (L3) The sender's tag for slot `π x` is computed on the receiver's label. -/
theorem honest_check {Δ : L} (hΔ : π Δ = 1) (a : ι → ZMod 2) (r : ι → L) (b : ι → ZMod 2)
    {x : L} (hx : x = mix a (eff r (fun _ => Δ) b)) :
    lam π Δ (π x) (mix a r) = x := by
  rw [hx, mix_eff_const, lam_pi_add_smul π hΔ]

/-- (L4) The sender's output label for slot `σ + u` is the receiver's label. -/
theorem honest_output {Δ : L} (hΔ : π Δ = 1) (a : ι → ZMod 2) (r : ι → L) (b : ι → ZMod 2)
    {y : L} (hy : y = mix a (eff r (fun _ => Δ) b)) {σ u : ZMod 2} (hu : u = σ + π y) :
    lam π Δ (σ + u) (mix a r) = y := by
  rw [hu, ← add_assoc, zmod2_add_self, zero_add]
  exact honest_check π hΔ a r b hy

/-- (L5) The receiver removes the pad and recovers the chosen message. -/
theorem honest_recover {M : Type*} [AddCommGroup M] (hM : ∀ m : M, m + m = 0)
    (Hout : ZMod 2 → L → M) (msg : ZMod 2 → M)
    {Δ : L} (hΔ : π Δ = 1) (a : ι → ZMod 2) (r : ι → L) (b : ι → ZMod 2)
    {y : L} (hy : y = mix a (eff r (fun _ => Δ) b)) {σ u : ZMod 2} (hu : u = σ + π y) :
    let Y : ZMod 2 → M := fun h => msg h + Hout (h + u) (lam π Δ (h + u) (mix a r))
    Y σ + Hout (σ + u) y = msg σ := by
  intro Y
  simp only [Y, honest_output π hΔ a r b hy hu, add_assoc, hM, add_zero]

/-- (L6) Adding an even `Γ` to an odd difference keeps it odd, and moves a
label in the same way as replacing the difference. -/
theorem tweak {Δ₀ Γ : L} (hΔ₀ : π Δ₀ = 1) (hΓ : π Γ = 0) (r : L) (b : ZMod 2) :
    π (Δ₀ + Γ) = 1 ∧ (r + b • Δ₀) + b • Γ = r + b • (Δ₀ + Γ) := by
  refine ⟨by simp [hΔ₀, hΓ], ?_⟩
  rw [smul_add, add_assoc]

/-- (L7) Shifting the choice vector by `w` shifts the combined label by
`∑ (a i * w i) • D i`. -/
theorem mix_eff_add (a : ι → ZMod 2) (c0 D : ι → L) (b w : ι → ZMod 2) :
    mix a (eff c0 D (b + w)) = mix a (eff c0 D b) + ∑ i, (a i * w i) • D i := by
  simp only [mix, eff, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, add_smul, smul_add, smul_smul]
  rw [add_assoc]

/-- (L7) If the shift `w` only touches rows with difference `Dstar`, the combined
label moves by `⟨a, w⟩ • Dstar`. -/
theorem mix_eff_add_class (a : ι → ZMod 2) (c0 D : ι → L) (b w : ι → ZMod 2) {Dstar : L}
    (hw : ∀ i, w i ≠ 0 → D i = Dstar) :
    mix a (eff c0 D (b + w)) = mix a (eff c0 D b) + dot a w • Dstar := by
  rw [mix_eff_add, dot, sum_smul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : w i = 0
  · simp [h]
  · rw [hw i h]

end EchoOT.BatchOT
