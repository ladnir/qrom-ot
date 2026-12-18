module

public import QromOT.Grouped.KeyTest

/-! # The key-switch telescope, with one concrete test per other column -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Switch

open Cslib Finset QromOT.BatchOTq
variable {P : Params} {S : Shape P} [Nonempty S.Table] [Nonempty P.RowPub]
  (key : ProbComp P.KeyCoins) (f : View S)

def gap (A B : Finset S.A) :=
  |(hybrid key f A true).toReal - (hybrid key f B true).toReal|

def chain (B : Finset S.A) : List S.A → ℝ
  | [] => 0
  | a :: l => advantage key (test key f (B ∪ l.toFinset) a) + chain B l

/-- The list orders the tests. Neither calls nor work are implicit in the
advantages. Each test uses an independent challenge at its own position. -/
theorem telescope (B : Finset S.A) (l : List S.A) (hd : l.Nodup)
    (hm : ∀ a ∈ l, a ∉ B ∧ Blind f a) :
    gap key f (B ∪ l.toFinset) B ≤ chain key f B l := by
  induction l with
  | nil => simp [gap,chain]
  | cons a l ih =>
    have ha := hm a (by simp)
    have hn : a ∉ B ∪ l.toFinset := by simp [ha.1,(List.nodup_cons.mp hd).1]
    have hl := ih (List.nodup_cons.mp hd).2 fun i hi => hm i (List.mem_cons_of_mem _ hi)
    rw [chain, List.toFinset_cons, union_insert, ← step key f _ a hn ha.2]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl hl)

theorem sender (a : S.A) (hf : ∀ j, j ≠ a → Blind f j) :
    gap key f univ {a} ≤ chain key f {a} (univ.erase a).toList := by
  have h := telescope key f {a} (univ.erase a).toList (nodup_toList _) (by
    intro j hj
    have hj' := (mem_erase.mp (mem_toList.mp hj)).1
    exact ⟨by simp [hj'], hf j hj'⟩)
  rw [toList_toFinset, singleton_union, insert_erase (mem_univ a)] at h
  exact h

theorem honest_switch (a : S.A) (hf : Blind f a) :
    gap key f {a} ∅ = advantage key (test key f ∅ a) := by
  have h := step key f ∅ a (notMem_empty _) hf
  rw [insert_empty_eq] at h
  exact h

omit [Nonempty S.Table] [Nonempty P.RowPub] in
/-- Relabel each group independently so the same column a carries that
group's chosen key. -/
def permute (S : Shape P) (b : S.G → S.A) (a : S.A) {X : Type} :
    (S.A → S.G → X) ≃ (S.Index → X) where
  toFun f j := f (Equiv.swap a (b j.1) j.2) j.1
  invFun f t i := f (i,Equiv.swap a (b i) t)
  left_inv f := by funext t i; simp
  right_inv f := by funext j; simp

omit [Nonempty S.Table] [Nonempty P.RowPub] in
theorem selected_column (b : S.G → S.A) (a : S.A) (B : Public S)
    (x : S.A → Column S) (r : S.A → Coin S) (j : S.Index) :
    permute S b a (columns (S := S) B {a} x r) j =
      if j.2 = b j.1 then P.pubKey (B j.1) (r a j.1) else permute S b a x j := by
  have he : Equiv.swap a (b j.1) j.2 = a ↔ j.2 = b j.1 := by
    rw [← Equiv.eq_symm_apply]; simp
  simp [permute, columns, honest, he, ite_apply]
  split <;> simp_all

end QromOT.BatchOT.Grouped.Shape.Switch
