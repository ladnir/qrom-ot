module

public import QromOT.Grouped.Passing
public import QromOT.Algebra.Separation

/-!
# Separation and tweak failures for grouped choices
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

open Finset Separation
open scoped Classical

/-- Count a symmetric failure once per unordered pair. The denominator can
be kept as an integer, including when the exponent is zero. -/
theorem unordered_bound {B Ω : Type*} [Fintype B] [Fintype Ω]
    (bad : B → B → Ω → Prop) [∀ x y, DecidablePred (bad x y)] (hself : ∀ b ω, ¬ bad b b ω)
    (hsym : ∀ b b' ω, bad b b' ω → bad b' b ω)
    (d n : ℕ) (hpair : ∀ b b', b ≠ b' → (univ.filter (bad b b')).card * d ≤ n) :
    (univ.filter fun ω => ∃ b b', bad b b' ω).card * d ≤
      Nat.choose (Fintype.card B) 2 * n := by
  let E (s : Finset B) := univ.filter fun ω => ∃ b ∈ s, ∃ b' ∈ s, bad b b' ω
  let P := powersetCard 2 (univ : Finset B)
  have cover : (univ.filter fun ω => ∃ b b', bad b b' ω) ⊆ P.biUnion E := by
    intro ω hω
    obtain ⟨b, b', h⟩ := (mem_filter.mp hω).2
    have ne : b ≠ b' := by rintro rfl; exact hself b ω h
    exact mem_biUnion.mpr ⟨{b,b'}, mem_powersetCard.mpr ⟨subset_univ _, card_pair ne⟩,
      mem_filter.mpr ⟨mem_univ _, b, by simp, b', by simp, h⟩⟩
  calc
    _ ≤ (∑ s ∈ P, (E s).card) * d :=
      Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ s ∈ P, (E s).card * d := sum_mul ..
    _ ≤ ∑ _s ∈ P, n := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨b,b',hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (hpair b b' hne)
      intro ω hω
      simp only [E, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hω ⊢
      obtain ⟨u,hu,v,hv,h⟩ := hω
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd h (hself _ _)
      · exact h
      · exact hsym _ _ _ h
      · exact absurd h (hself _ _)
    _ = _ := by simp [P]

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
variable (π : L →ₗ[ZMod 2] ZMod 2) {ι B J : Type*}

theorem conflict_irrefl (x : ι → L) : ¬ Conflict π x x := by
  rintro ⟨z,hz,hn,-⟩
  have hz' : z ∈ (⊥ : Submodule (ZMod 2) L) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i,-,rfl⟩
      exact show x i + x i = 0 from add_self_eq_zero_of_zmod2 _) hz
  exact hn hz'

variable [Fintype ι]

theorem separated_line (a : J → ι → ZMod 2) (g : J → ZMod 2 → L → ZMod 2)
    (x y : ι → L) :
    Separated π a g x (x+y) 0 (fun _ => 1) ↔
      ∃ j, π (mix (a j) x) = π (mix (a j) y) ∧ mix (a j) x ≠ mix (a j) y ∧
        g j (π (mix (a j) x)) (mix (a j) x) ≠ g j (π (mix (a j) y)) (mix (a j) y) := by
  have e0 : eff x (x+y) 0 = x := by ext; simp [eff]
  have e1 : eff x (x+y) (fun _ => 1) = y := by
    ext; simp [eff, ← add_assoc, add_self_eq_zero_of_zmod2]
  unfold Separated checkLabel
  rw [e0, e1]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [DecidableEq ι] [Fintype B] [Fintype L] [DecidableEq L] {k m : ℕ}

/-- No linearity in the raw inputs is required. The packing map still acts on
binary coordinates, and the count depends on the number of raw inputs. -/
theorem separation_bound (pack : (ι → ZMod 2) →ₗ[ZMod 2] (Fin k → F)) (t : Fin m → F)
    (hpack : Function.Injective pack) (ht : Function.Injective t) (c : B → ι → L) :
    (univ.filter fun ω : Coins F L m => ¬ Separates π (col pack t ω.1) ω.2 c).card *
        8 ^ (m - 2 * (k - 1)) ≤
      Nat.choose (Fintype.card B) 2 *
        (7 ^ (m - 2 * (k - 1)) * Fintype.card (Coins F L m)) := by
  let bad (u v : B) (ω : Coins F L m) := Conflict π (c u) (c v) ∧
    ¬ Separated π (col pack t ω.1) ω.2 (c u) (c u + c v) 0 (fun _ => 1)
  have e : ∀ ω : Coins F L m, (¬ Separates π (col pack t ω.1) ω.2 c) ↔
      ∃ u v, bad u v ω := by simp [Separates, bad]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (unordered_bound bad (fun b _ h => conflict_irrefl π _ h.1) ?_ _ _ ?_)
  · intro ω h
    rw [mem_filter]
    exact ⟨mem_univ _, (e ω).mp (mem_filter.mp h).2⟩
  · rintro u v ω ⟨hn,hs⟩
    refine ⟨by rw [Conflict, add_comm]; exact hn, fun h => hs ?_⟩
    rw [separated_line] at h ⊢
    obtain ⟨j,hj,hne,hg⟩ := h
    exact ⟨j,hj.symm,Ne.symm hne,Ne.symm hg⟩
  · intro u v _
    by_cases h : Conflict π (c u) (c v)
    · simpa only [bad, h, true_and] using
        pair_escape π pack t (c u) (c u + c v) hpack ht h
    · simp [bad, h]

end QromOT.BatchOT.Grouped
