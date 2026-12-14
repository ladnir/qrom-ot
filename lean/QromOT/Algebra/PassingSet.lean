module

public import QromOT.Algebra.Label
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The choice vectors that pass a malicious sender's checks

A malicious sender fixes, for each row `i`, the two effective labels `c0 i` and
`c0 i + D i`. Check `j` combines the rows with the binary column `a j`, the tag
oracle is `g j slot label`, and the sender sent the tag bits `T j slot`. A raw
choice vector `b` passes when, for every check, the tag in the slot of the
receiver's combined label agrees with the oracle on that label.

Assume every pair of choice vectors whose difference span meets `ker π`
nontrivially is separated by some check (two labels in the same slot with
different oracle tags). Then the passing set is an affine subspace through any
passing `bstar`. Its direction `K` lives on a single class of rows with one
odd difference `Dstar`, and inside that class it is cut out by one homogeneous
linear condition per check (`passing_affine`).
-/

@[expose] public section

namespace QromOT.BatchOT

open Finset

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] (π : L →ₗ[ZMod 2] ZMod 2)
variable {ι : Type*} [Fintype ι] {J : Type*}
variable (a : J → ι → ZMod 2) (g : J → ZMod 2 → L → ZMod 2) (T : J → ZMod 2 → ZMod 2)
variable (c0 D : ι → L)

/-- The combined label of check `j` for raw choice `b` (the paper's `x_j(b)`). -/
def checkLabel (j : J) (b : ι → ZMod 2) : L := mix (a j) (eff c0 D b)

/-- The choice `b` passes every check: the sent tag in the slot of the combined
label equals the oracle tag on that label. -/
def Passes (b : ι → ZMod 2) : Prop :=
  ∀ j, T j (π (checkLabel a c0 D j b)) = g j (π (checkLabel a c0 D j b)) (checkLabel a c0 D j b)

/-- Some check puts two different labels for `b` and `b'` in the same slot with
different oracle tags. This does not mention the sent tags. -/
def Separated (b b' : ι → ZMod 2) : Prop :=
  ∃ j, π (checkLabel a c0 D j b) = π (checkLabel a c0 D j b') ∧
    checkLabel a c0 D j b ≠ checkLabel a c0 D j b' ∧
    g j (π (checkLabel a c0 D j b)) (checkLabel a c0 D j b) ≠
      g j (π (checkLabel a c0 D j b')) (checkLabel a c0 D j b')

/-- The differences on the rows where `b` and `b'` disagree span a nonzero
vector with public bit `0`. -/
def NeedsSeparation (b b' : ι → ZMod 2) : Prop :=
  ∃ z ∈ Submodule.span (ZMod 2) (D '' {i | b i ≠ b' i}), z ≠ 0 ∧ π z = 0

/-- The tag condition of `passing_affine` for the class with difference `Dstar`:
`w` lives on rows with difference `Dstar`, and every check that `w` flips has
the sent tag in the other slot equal to the oracle tag on the shifted label. -/
def classSubmodule (bstar : ι → ZMod 2) (Dstar : L) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | (∀ i, w i ≠ 0 → D i = Dstar) ∧ ∀ j, dot (a j) w = 1 →
    T j (π (checkLabel a c0 D j bstar) + 1) =
      g j (π (checkLabel a c0 D j bstar) + 1) (checkLabel a c0 D j bstar + Dstar)}
  zero_mem' := ⟨fun i h => absurd rfl h, fun j h => by simp at h⟩
  add_mem' := by
    rintro w w' ⟨hw, hwj⟩ ⟨hw', hwj'⟩
    refine ⟨fun i h => ?_, fun j h => ?_⟩
    · by_cases hi : w i = 0
      · exact hw' i (by simpa [hi] using h)
      · exact hw i hi
    · rw [dot_add] at h
      rcases zmod2_cases (dot (a j) w) with h0 | h1
      · exact hwj' j (by simpa [h0] using h)
      · exact hwj j h1
  smul_mem' := by
    rintro c w ⟨hw, hwj⟩
    refine ⟨fun i h => hw i fun h' => h (by simp [h']), fun j h => hwj j ?_⟩
    rw [dot_smul] at h
    exact zmod2_eq_one_of_ne_zero fun h' => by simp [h'] at h

/-- (P1) Separated choices cannot both pass, whatever tags were sent. -/
theorem not_both_pass {b b' : ι → ZMod 2} (h : Separated π a g c0 D b b') :
    ¬ (Passes π a g T c0 D b ∧ Passes π a g T c0 D b') := by
  rintro ⟨hb, hb'⟩
  obtain ⟨j, hslot, -, hg⟩ := h
  exact hg ((hb j).symm.trans (hslot ▸ hb' j))

omit [Fintype ι] in
/-- (P2) Disagreement on two rows with different nonzero differences needs
separation: the two differences span a plane, which meets `ker π`. -/
theorem needsSeparation_of_two_classes {b b' : ι → ZMod 2} {i k : ι}
    (hi : b i ≠ b' i) (hk : b k ≠ b' k) (hDi : D i ≠ 0) (hDk : D k ≠ 0) (hik : D i ≠ D k) :
    NeedsSeparation π D b b' := by
  have mi : D i ∈ Submodule.span (ZMod 2) (D '' {i | b i ≠ b' i}) :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have mk : D k ∈ Submodule.span (ZMod 2) (D '' {i | b i ≠ b' i}) :=
    Submodule.subset_span ⟨k, hk, rfl⟩
  by_cases h0 : π (D i) = 0
  · exact ⟨D i, mi, hDi, h0⟩
  by_cases h1 : π (D k) = 0
  · exact ⟨D k, mk, hDk, h1⟩
  refine ⟨D i + D k, add_mem mi mk, fun h => hik (eq_of_add_eq_zero_of_zmod2 h), ?_⟩
  rw [map_add, zmod2_eq_one_of_ne_zero h0, zmod2_eq_one_of_ne_zero h1]
  rfl

omit [Fintype ι] in
/-- (P2) Disagreement on a row with a nonzero even difference needs separation. -/
theorem needsSeparation_of_even {b b' : ι → ZMod 2} {i : ι}
    (hi : b i ≠ b' i) (hDi : D i ≠ 0) (h0 : π (D i) = 0) :
    NeedsSeparation π D b b' :=
  ⟨D i, Submodule.subset_span ⟨i, hi, rfl⟩, hDi, h0⟩

/-- (P3) Within one odd class, a shift `w` of a passing choice passes exactly
when every check that `w` flips has the right tag in the other slot. -/
theorem class_test {Dc : L} (hDc : π Dc = 1) {w : ι → ZMod 2}
    (hw : ∀ i, w i ≠ 0 → D i = Dc) {bstar : ι → ZMod 2} (hb : Passes π a g T c0 D bstar) :
    Passes π a g T c0 D (bstar + w) ↔
      ∀ j, dot (a j) w = 1 → T j (π (checkLabel a c0 D j bstar) + 1) =
        g j (π (checkLabel a c0 D j bstar) + 1) (checkLabel a c0 D j bstar + Dc) := by
  refine forall_congr' fun j => ?_
  have hx : checkLabel a c0 D j (bstar + w) = checkLabel a c0 D j bstar + dot (a j) w • Dc :=
    mix_eff_add_class (a j) c0 D bstar w hw
  rw [hx]
  rcases zmod2_cases (dot (a j) w) with h | h
  · simpa [h] using hb j
  · simp [h, hDc]

section Main

variable {π a g T c0 D}

/-- Two passing choices disagree only on rows that share one odd difference. -/
theorem class_of_both_pass (hD : ∀ i, D i ≠ 0)
    (hsep : ∀ b b', NeedsSeparation π D b b' → Separated π a g c0 D b b')
    {b b' : ι → ZMod 2} (hb : Passes π a g T c0 D b) (hb' : Passes π a g T c0 D b')
    {i k : ι} (hi : b i ≠ b' i) (hk : b k ≠ b' k) :
    D i = D k ∧ π (D i) = 1 := by
  have nb : ¬ Separated π a g c0 D b b' := fun h => not_both_pass π a g T c0 D h ⟨hb, hb'⟩
  refine ⟨by_contra fun hne => nb (hsep _ _ (needsSeparation_of_two_classes π D hi hk
    (hD i) (hD k) hne)), zmod2_eq_one_of_ne_zero fun h0 => nb (hsep _ _
    (needsSeparation_of_even π D hi (hD i) h0))⟩

/-- Two shifts of a passing choice that both pass use the same class. -/
theorem same_class (hD : ∀ i, D i ≠ 0)
    (hsep : ∀ b b', NeedsSeparation π D b b' → Separated π a g c0 D b b')
    {bstar w w' : ι → ZMod 2} (hb : Passes π a g T c0 D bstar)
    (hw : Passes π a g T c0 D (bstar + w)) (hw' : Passes π a g T c0 D (bstar + w'))
    {i k : ι} (hi : w i ≠ 0) (hk : w' k ≠ 0) : D i = D k ∧ π (D i) = 1 := by
  have diff : ∀ {v : ι → ZMod 2} {l : ι}, v l ≠ 0 → bstar l ≠ (bstar + v) l := by
    intro v l h e
    exact h (by simpa using e)
  by_cases hik : w k = 0
  · by_cases hki : w' i = 0
    · refine class_of_both_pass hD hsep hw hw' (i := i) (k := k) ?_ ?_
      · simpa [hki] using hi
      · simpa [hik] using hk
    · exact class_of_both_pass hD hsep hb hw' (diff hki) (diff hk)
  · exact class_of_both_pass hD hsep hb hw (diff hi) (diff hik)

/-- (P4) The passing set is the affine subspace `bstar + K`. If `K` is not
trivial, it lives on the rows of one odd difference `Dstar` and is cut out
there by one homogeneous linear condition per check. -/
theorem passing_affine (hD : ∀ i, D i ≠ 0)
    (hsep : ∀ b b', NeedsSeparation π D b b' → Separated π a g c0 D b b')
    {bstar : ι → ZMod 2} (hb : Passes π a g T c0 D bstar) :
    ∃ K : Submodule (ZMod 2) (ι → ZMod 2),
      (∀ b, Passes π a g T c0 D b ↔ b - bstar ∈ K) ∧
      (K ≠ ⊥ → ∃ Dstar, π Dstar = 1 ∧ ∀ w, w ∈ K ↔
        (∀ i, w i ≠ 0 → D i = Dstar) ∧ ∀ j, dot (a j) w = 1 →
          T j (π (checkLabel a c0 D j bstar) + 1) =
            g j (π (checkLabel a c0 D j bstar) + 1) (checkLabel a c0 D j bstar + Dstar)) := by
  classical
  by_cases hex : ∃ w, w ≠ 0 ∧ Passes π a g T c0 D (bstar + w)
  · obtain ⟨w0, hw0, hp0⟩ := hex
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hw0
    have hDstar : π (D i0) = 1 := (same_class hD hsep hb hp0 hp0 hi0 hi0).2
    have mem : ∀ w, w ∈ classSubmodule π a g T c0 D bstar (D i0) ↔
        Passes π a g T c0 D (bstar + w) := by
      intro w
      constructor
      · rintro ⟨hw, hwj⟩
        exact (class_test π a g T c0 D hDstar hw hb).2 hwj
      · intro hp
        have hw : ∀ i, w i ≠ 0 → D i = D i0 := fun i hi =>
          (same_class hD hsep hb hp hp0 hi hi0).1
        exact ⟨hw, (class_test π a g T c0 D hDstar hw hb).1 hp⟩
    refine ⟨classSubmodule π a g T c0 D bstar (D i0), fun b => ?_, fun _ => ⟨D i0, hDstar,
      fun w => Iff.rfl⟩⟩
    rw [mem, add_sub_cancel]
  · simp only [not_exists, not_and] at hex
    refine ⟨⊥, fun b => ?_, fun h => absurd rfl h⟩
    rw [Submodule.mem_bot]
    constructor
    · intro hp
      by_contra hne
      exact hex _ hne (by rwa [add_sub_cancel])
    · intro h
      rwa [sub_eq_zero.mp h]

end Main

end QromOT.BatchOT
