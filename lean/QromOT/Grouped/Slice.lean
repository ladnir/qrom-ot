module

public import QromOT.Grouped.Oracle
public import QromOT.Common.Basic

/-! # Simultaneous resampling of an injective family of typed cells -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped

open scoped Classical BigOperators

structure Slice {X : Type} (V : X → Type) (I Y : Type) where
  cell : I ↪ X
  code : ∀ i, V (cell i) ≃ Y

namespace Slice

variable {X I Y : Type} {V : X → Type} (A : Slice V I Y)
abbrev Table {X : Type} (V : X → Type) := ∀ x, V x

def read (T : Table V) (i : I) := A.code i (T (A.cell i))

def write (T : Table V) (v : I → Y) (x : X) : V x :=
  if h : ∃ i, A.cell i = x then
    h.choose_spec ▸ (A.code h.choose).symm (v h.choose)
  else T x

theorem at_cell (T : Table V) (v : I → Y) (i : I) :
    A.write T v (A.cell i) = (A.code i).symm (v i) := by
  have h : ∃ j, A.cell j = A.cell i := ⟨i,rfl⟩
  unfold write
  rw [dite_eq_left h]
  have aux (j : I) (e : A.cell j = A.cell i) :
      (e ▸ (A.code j).symm (v j) : V (A.cell i)) = (A.code i).symm (v i) := by
    have he := A.cell.injective e
    subst j
    rfl
  exact aux h.choose h.choose_spec

theorem miss (T : Table V) (v : I → Y) {x : X} (h : ∀ i, A.cell i ≠ x) :
    A.write T v x = T x := dite_eq_right (not_exists.mpr h)

theorem read_write (T : Table V) (v : I → Y) : A.read (A.write T v) = v := by
  funext i
  simp [read, at_cell]

theorem overwrite (T : Table V) (u v : I → Y) : A.write (A.write T u) v = A.write T v := by
  funext x
  by_cases e : ∃ i, A.cell i = x
  · obtain ⟨i,rfl⟩ := e
    rw [at_cell,at_cell]
  · simp [write,e]

theorem restore (T : Table V) : A.write T (A.read T) = T := by
  funext x
  by_cases e : ∃ i, A.cell i = x
  · obtain ⟨i,rfl⟩ := e
    rw [at_cell,read,Equiv.symm_apply_apply]
  · exact A.miss _ _ (not_exists.mp e)

def exchange : Equiv.Perm (Table V × (I → Y)) :=
  (show Function.Involutive (fun w : Table V × (I → Y) => (A.write w.1 w.2, A.read w.1)) by
    intro w
    exact Prod.ext ((A.overwrite ..).trans (A.restore _)) (A.read_write ..)).toPerm

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [Fintype I] [DecidableEq I]
  [Fintype Y] [Nonempty Y]

theorem resample (f : Table V → (I → Y) → ℝ) :
    (𝔼 T, f T (A.read T)) = 𝔼 T, 𝔼 v, f (A.write T v) v := by
  have h := Fintype.expect_equiv A.exchange (fun w => f (A.write w.1 w.2) w.2)
    (fun w => f w.1 (A.read w.1)) (fun w => congrArg (f (A.write w.1 w.2))
      (A.read_write w.1 w.2).symm)
  simp only [QromOT.BatchOTq.expect_prod, Finset.expect_const Finset.univ_nonempty] at h
  exact h.symm

end Slice
end QromOT.BatchOT.Grouped
