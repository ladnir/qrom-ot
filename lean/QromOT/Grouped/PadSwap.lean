module

public import QromOT.Grouped.Score
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A simultaneous change of variables for all hidden seed pads

Draw one independent base seed per branch, and one *common* nonzero shift.
In the installed table use the shifted seeds for discarded branches and
the base seeds for retained branches. For each fixed classical outcome this
is a permutation of the seed vector. The installed addresses are disjoint
from every retained read, independently of which branches will be retained.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped.PadSwap

open scoped BigOperators

variable {J L Y : Type} [AddCommGroup L] [DecidableEq L]

abbrev Source (J L Y : Type) := (J → L) × (J → L → Y) × (J → Y)
abbrev Shift (L : Type) [Zero L] := {u : L // u ≠ 0}

/-- One overwritten cell in each branch domain. -/
def overlay (r : J → L) (n : Shift L) (T : J → L → Y) (v : J → Y) (j : J) : L → Y :=
  Function.update (T j) (r j + n.val) (v j)

theorem retained (r : J → L) (n : Shift L) (T : J → L → Y) (v : J → Y) (j : J) :
    overlay r n T v j (r j) = T j (r j) :=
  Function.update_of_ne (by simpa using n.property) _ _

theorem installed (r : J → L) (n : Shift L) (T : J → L → Y) (v : J → Y) (j : J) :
    overlay r n T v j (r j + n.val) = v j :=
  Function.update_self _ _ _

omit [DecidableEq L] in
/-- Each fixed address occurs in at most one shift, even across a
superposition of all the branch domains. -/
theorem unique_shift {r : J → L} {n n' : Shift L} {j : J} {x : L}
    (h : x = r j + n.val) (h' : x = r j + n'.val) : n = n' :=
  Subtype.ext (add_left_cancel (h.symm.trans h'))

def swap (n : Shift L) (x : Source J L Y) : Source J L Y :=
  (x.1, overlay x.1 n x.2.1 x.2.2, fun j => x.2.1 j (x.1 j + n.val))

theorem involutive (n : Shift L) : Function.Involutive (swap (J := J) (Y := Y) n) := by
  rintro ⟨r,T,v⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j y
    by_cases e : y = r j + n.val
    · subst y; exact installed r n (overlay r n T v) (fun k => T k (r k + n.val)) j
    · simp [swap, overlay, e]
  · funext j
    exact installed r n T v j

def exchange (n : Shift L) : Equiv.Perm (Source J L Y) :=
  (involutive n).toPerm

/-- Choice of retained branches, fixed only within a classical summand. -/
def translate (keep : J → Bool) (n : Shift L) : Equiv.Perm (Source J L Y) :=
  Equiv.prodCongr (Equiv.addRight (fun j => if keep j then 0 else n.val)) (Equiv.refl _)

def realView (keep : J → Bool) (r : J → L) (T : J → L → Y) (j : J) : Option L × Y :=
  (if keep j then some (r j) else none, T j (r j))

def fakeView (keep : J → Bool) (x : Source J L Y) (j : J) : Option L × Y :=
  if keep j then (some (x.1 j), x.2.1 j (x.1 j)) else (none,x.2.2 j)

theorem view_eq (keep : J → Bool) (n : Shift L) (x : Source J L Y) :
    realView keep ((translate keep n) x).1 (swap n x).2.1 = fakeView keep x := by
  funext j
  by_cases e : keep j = true
  · simp [realView, fakeView, translate, e, swap, retained]
  · simp [realView, fakeView, translate, e, swap, installed]

variable {Ω : Type} [Fintype Ω] [Fintype J] [DecidableEq J] [Fintype L] [Fintype Y]

/-- The classical outcome may be the result of an arbitrary quantum
prefix. Each summand can include the probability of that outcome and the
continuation on its conditional quantum state. No conditioning on a
classical transcript of oracle queries is involved. -/
theorem relabel (keep : Ω → J → Bool) (n : Shift L)
    (f : Ω → (J → L → Y) → (J → Option L × Y) → ℝ) :
    (𝔼 x : Source J L Y, ∑ ω, f ω (swap n x).2.1 (fakeView (keep ω) x)) =
    (𝔼 x : Source J L Y, ∑ ω, f ω x.2.1 (realView (keep ω) x.1 x.2.1)) := by
  rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Fintype.expect_equiv ((exchange n).trans (translate (keep ω) n)) _ _ fun x => ?_
  exact congrArg (f ω (swap n x).2.1) (view_eq (keep ω) n x).symm

end QromOT.BatchOT.Grouped.PadSwap
