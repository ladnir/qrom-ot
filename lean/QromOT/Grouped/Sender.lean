import QromOT.Grouped.Correction

/-! # Masking for the actual correction computed on passing labels -/

noncomputable section

namespace QromOT.BatchOT.Grouped
open scoped Classical
open Cslib.Probability Cslib.Probability.PMF FS.Growing.Matrix
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {n d : ℕ} {L G I A J : Type*} [AddCommGroup L] [Module (ZMod 2) L]
  [Fintype G] [Fintype I] [Fintype A]
variable (π : L →ₗ[ZMod 2] ZMod 2) (idx : (Fin n ⊕ Fin d) ≃ G × I)

/-- Use the transpose on a unit vector to read an output row. -/
def outputRow (u : Seed n d) (j : Fin n) (p : G × I) : ZMod 2 :=
  Bt u (Pi.single j 1) (idx.symm p)

/-- The exact value sent by the receiver for its private choice σ. -/
def correction (σ : Bits n) (u : Seed n d) (x : G × I → L) : Bits n :=
  fun j => σ j + π (mix (outputRow idx u j) x)

theorem correction_eq (σ : Bits n) (u : Seed n d) (x : G × I → L) :
    correction π idx σ u x = σ + B u (π ∘ x ∘ idx) := by
  ext j
  simp only [correction, Pi.add_apply, mix, map_sum, map_smul, smul_eq_mul]
  congr 1
  rw [← Equiv.sum_comp idx]
  have h := (dot_B u (Pi.single j 1) (π ∘ x ∘ idx)).symm
  rw [single_dotProduct, one_mul] at h
  simpa only [dotProduct, outputRow, Equiv.symm_apply_apply, Function.comp_apply] using h

variable {π} {a : J → G × I → ZMod 2} {g : J → ZMod 2 → L → ZMod 2}
  {T : J → ZMod 2 → ZMod 2} {c : G → A → I → L}

theorem passing_encoding (hc : ∀ i, Function.Injective (c i))
    (hs : Separates π a g (selected c)) :
    Function.Injective (fun b : ↥(passing π a g T c) => π ∘ selected c b.val ∘ idx) := by
  intro b b' he
  apply Subtype.ext
  have hb := (Finset.mem_filter.mp b.property).2
  have hb' := (Finset.mem_filter.mp b'.property).2
  apply selected_injective hc
  apply eq_of_slots (x := 0) (compatible hs hb hb')
  funext i
  simpa [slots] using congrFun he (idx.symm i)

/-- For any fixed sender table, checks and tag replies, charge the joint
distance of the matrix and the correction, including the chance of passing.
The empty case has zero cost by definition. -/
theorem passing_correction_bound (hc : ∀ i, Function.Injective (c i))
    (hs : Separates π a g (selected c)) (σ : Bits n) :
    correctionCost (fun b : ↥(passing π a g T c) => π ∘ selected c b.val ∘ idx)
      (fun _ => σ) ≤ 1 / (2 * Real.sqrt (2^d)) :=
  correction_bound (passing_encoding idx hc hs) _

/-- Nonempty case stated directly with the receiver's message and the
cardinality of the actual raw input space. -/
theorem actual_correction_bound [DecidableEq G] (hc : ∀ i, Function.Injective (c i))
    (hs : Separates π a g (selected c)) (σ : Bits n)
    (hsize : Fintype.card (G → A) = 2^(n+d))
    [Nonempty ↥(passing π a g T c)] :
    ((passing π a g T c).card : ℝ) / Fintype.card (G → A) *
      dist (seededHash (𝒰 (Seed n d)) (𝒰 ↥(passing π a g T c))
        (fun u b => correction π idx σ u (selected c b.val)))
        ((𝒰 (Seed n d)).bind fun u => (𝒰 (Bits n)).map (u, ·)) ≤
      1 / (2 * Real.sqrt (2^d)) := by
  have h := passing_correction_bound (T := T) idx hc hs σ
  simp only [correctionCost, (inferInstance : Nonempty ↥(passing π a g T c)), ↓reduceDIte,
    Fintype.card_coe] at h
  simp only [hsize, Nat.cast_pow, Nat.cast_ofNat, correction_eq]
  exact h

end QromOT.BatchOT.Grouped
