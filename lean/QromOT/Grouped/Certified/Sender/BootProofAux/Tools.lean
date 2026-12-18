import QromOT.Grouped.Certified.Sender.BootWords
import QromOT.Grouped.Certified.Compile.Programs.Start

/-! # X4b′ (tools): generic word lemmas for the boot word

* `cases_ppt`: a finite case split on a polynomial-time decidable value.
* `flatTab_ppt`: the concatenation of `m` computed words, indexed by a unary position.
* `word_dpiFin`, `word_dpi`: the words of dependent tuples are the concatenated blocks.
* `map_finRange_groupAt`: lists over the groups as lists over unary positions.
* `takeDrop`: slicing an append at the length of its first part.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing

/-! ### Finite case splits -/

section Cases
variable {X Y β : Type} [DecidableEq Y] {enc : X ↪ List Bool} {encB : β ↪ List Bool}

theorem foldr_select (p : X → Y) (F : Y → X → β) (d : Y) (x : X) :
    ∀ l : List Y, p x ∈ l →
      l.foldr (fun y acc => if p x = y then F y x else acc) (F d x) = F (p x) x
  | [], h => absurd h List.not_mem_nil
  | y :: l, h => by
    rw [List.foldr_cons]
    by_cases hy : p x = y
    · rw [if_pos hy, hy]
    · rw [if_neg hy]
      exact foldr_select p F d x l ((List.mem_cons.mp h).resolve_left hy)

/-- **A finite case split** on a value with polynomial-time equality tests. -/
theorem cases_ppt [Fintype Y] [Nonempty Y] (p : X → Y)
    (hp : ∀ y, ComputableInPolyTime (fun x => decide (p x = y)) enc encBool)
    (F : Y → X → β) (hF : ∀ y, ComputableInPolyTime (F y) enc encB) :
    ComputableInPolyTime (fun x => F (p x) x) enc encB := by
  obtain ⟨d⟩ := ‹Nonempty Y›
  have key : ∀ l : List Y, ComputableInPolyTime
      (fun x => l.foldr (fun y acc => if p x = y then F y x else acc) (F d x)) enc encB := by
    intro l
    induction l with
    | nil => exact hF d
    | cons y l ih => exact ite_decide (hp y) (hF y) ih
  refine (key Finset.univ.toList).of_enc_eq fun x => ?_
  rw [foldr_select p F d x _ (Finset.mem_toList.mpr (Finset.mem_univ _))]

end Cases

/-! ### Tabulated words -/

/-- **The concatenation of `m` computed words**, at unary positions `0, …, m - 1`. -/
theorem flatTab_ppt {X : Type} {e : X ↪ List Bool} {m : X → ℕ} {f : X × ℕ → List Bool}
    (hm : ComputableInPolyTime m e encUnary) (hf : ComputableInPolyTime f (encProd e encUnary) encBits) :
    ComputableInPolyTime (fun x => ((List.range (m x)).map fun i => f (x, i)).flatten) e encBits :=
  bitsFlatten (listTabulate (g := fun x i => f (x, i)) hm hf)

/-! ### Groups as unary positions -/

open StartAux (groupAt) in
theorem map_finRange_groupAt {α : Type} (k : ℕ) (f : Fin (n k) → α) :
    (List.finRange (n k)).map f = (List.range (n k)).map fun i => f (groupAt k i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_finRange] at h1
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  congr 1
  exact Fin.ext (by simp [groupAt, h1])

open StartAux (groupAt) in
theorem ofFn_groupAt {α : Type} (k : ℕ) (f : Fin (n k) → α) :
    List.ofFn f = (List.range (n k)).map fun i => f (groupAt k i) := by
  rw [List.ofFn_eq_map, map_finRange_groupAt]

/-! ### Dependent tuples -/

open TapeCode in
theorem word_dpiFin : (t : ℕ) → {F : Fin t → Type} → (A : (i : Fin t) → BitCode (F i)) →
    (f : (i : Fin t) → F i) → word (dpiFin t A) f = (List.ofFn fun i => word (A i) (f i)).flatten
  | 0, _, _, _ => rfl
  | t + 1, F, A, f => by
    change word ((A 0).prod (dpiFin t fun i => A i.succ)) ((Fin.consEquiv F).symm f) = _
    rw [QromOT.BatchOT.Global.CertifiedPartyUniform.word_prod, List.ofFn_succ, List.flatten_cons]
    congr 1
    exact word_dpiFin t (fun i => A i.succ) (fun i => f i.succ)

open TapeCode in
theorem word_dpi {F : Purpose → Type} (A : (d : Purpose) → BitCode (F d)) (f : (d : Purpose) → F d) :
    word (dpi A) f = (List.ofFn fun i : Fin 12 =>
      word (A (purposeIndex.symm i)) (f (purposeIndex.symm i))).flatten :=
  word_dpiFin 12 (fun i => A (purposeIndex.symm i)) _

theorem ofFn_purposes {α : Type} (g : Purpose → α) :
    (List.ofFn fun i : Fin 12 => g (purposeIndex.symm i)) = TableWords.purposes.map g := rfl

/-! ### Slicing appends -/

theorem take_append_of {a b : List Bool} {m : ℕ} (h : a.length = m) : (a ++ b).take m = a := by
  subst h; exact List.take_left' rfl

theorem drop_append_of {a b : List Bool} {m : ℕ} (h : a.length = m) : (a ++ b).drop m = b := by
  subst h; exact List.drop_left' rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
