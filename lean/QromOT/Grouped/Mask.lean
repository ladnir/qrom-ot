import QromOT.Regev.OutputMatrix
import QromOT.Grouped.Passing
import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.Uniform

/-!
# Hiding the correction for arbitrary passing sets

Use the actual systematic output matrix. Its random block has a uniform
inner product with every nonzero suffix. On identical suffixes the systematic
part separates distinct inputs with certainty.
-/

noncomputable section

namespace QromOT.BatchOT.Grouped

open Cslib.Probability Cslib.Probability.PMF FS.Growing.Matrix

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {n d : ℕ}
abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Raw (n d : ℕ) := Fin n ⊕ Fin d → ZMod 2

def block (u : Seed n d) (x : Bits d) : Bits n :=
  fun i => ∑ j, u i j * x j

theorem block_uniform (x : Bits d) (hx : x ≠ 0) :
    (𝒰 (Seed n d)).map (fun u => block u x) =
      𝒰 (Bits n) := by
  let f : Seed n d →+ Bits n :=
    { toFun := fun u => block u x
      map_zero' := by ext; simp [block]
      map_add' := by intros; ext; simp [block, add_mul, Finset.sum_add_distrib] }
  apply uniformOfFintype_map_addHom f
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj' : x j = 1 := zmod2_eq_one_of_ne_zero hj
  intro v
  refine ⟨fun i => Pi.single j (v i), ?_⟩
  ext i
  simp [f, block, Pi.single_apply, hj']

theorem systematic (u : Seed n d) (x : Raw n d) :
    B u x = (x ∘ Sum.inl) + block u (x ∘ Sum.inr) := by
  ext i
  simp [B_apply, block]

/-- Even the public shift can depend on the matrix, as long as it is the
same for all inputs. -/
theorem correction_universal (shift : Seed n d → Bits n) :
    IsTwoUniversal (𝒰 (Seed n d))
      (fun u (x : Raw n d) => shift u + B u x) := by
  intro x y hxy
  by_cases h : x ∘ Sum.inr = y ∘ Sum.inr
  · have e : {u : Seed n d | shift u + B u x = shift u + B u y} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u hu => hxy ?_
      have hu' : B u x = B u y := add_left_cancel hu
      rw [systematic, systematic, h] at hu'
      have eq := add_right_cancel hu'
      funext j
      cases j with
      | inl i => exact congrFun eq i
      | inr i => exact congrFun h i
    rw [e]
    simp
  · have hblock : IsDeltaUniversalHash (𝒰 (Seed n d)) block
        (Fintype.card (Bits n) : ENNReal)⁻¹ := by
      apply IsDeltaUniversalHash.of_map_sub_eq_uniform
      intro a b hab
      have hb (u : Seed n d) : block u a - block u b = block u (a - b) := by
        ext i
        simp [block, mul_sub, Finset.sum_sub_distrib]
      simp_rw [hb]
      exact block_uniform _ (sub_ne_zero.mpr hab)
    refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
      (hblock _ _ h (y ∘ Sum.inl - x ∘ Sum.inl))
    intro u hu
    have hu' : B u x = B u y := add_left_cancel hu
    rw [systematic, systematic] at hu'
    change block u (x ∘ Sum.inr) - block u (y ∘ Sum.inr) = y ∘ Sum.inl - x ∘ Sum.inl
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm, hu', add_comm]

end QromOT.BatchOT.Grouped
