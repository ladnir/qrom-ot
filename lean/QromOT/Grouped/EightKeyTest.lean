import QromOT.Grouped.EightKeyLaw
import QromOT.Security.Passive.Tails.Prob

/-! # Public-key switches for the one-head receiver

Each test uses one column of independent public matrices. The selected
secret stays local in all seven changes for a dishonest sender. In the
passive case a single additional test changes the selected column.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open Cslib QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows QromOT.BatchOTq.Passive.Tails
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

def publicMatrices (S : Suite) : Grouped.Slice S.Value S.G Ring.Matrix where
  cell := ⟨fun i => ⟨.matrix,i⟩, by intro i j h; simpa using h⟩
  code _ := Equiv.refl _

namespace Switch
variable (S : Suite)

abbrev Coin := S.G → S.SK
abbrev Column := S.G → Ring.Triple
abbrev Public := S.G → Ring.Matrix
abbrev Challenge := Public S × Column S

/-- The key test has no access to the coins used for the challenge. -/
abbrev Test := Challenge S → PMF Bool
abbrev View := S.Book → (Digit → Column S) → (Digit → Coin S) → PMF Bool

variable {S}
section
variable (key : ProbComp S.SK)

def honest (B : Public S) (r : Coin S) : Column S := fun i => S.pub (B i) (r i)

def columns (B : Public S) (A : Finset Digit) (x : Digit → Column S) (r : Digit → Coin S)
    (a : Digit) : Column S := if a ∈ A then honest (S := S) B (r a) else x a

/-- The assumption on a view is an information-flow condition only. -/
def Blind (f : View S) (a : Digit) : Prop :=
  ∀ T K r t, f T K (Function.update r a t) = f T K r


def challenge (real : Bool) : PMF (Challenge S) :=
  (𝒰 (Public S)).bind fun B =>
    if real then (samplePi key).eval.map fun r => (B,honest (S := S) B r)
    else (𝒰 (Column S)).map fun K => (B,K)

def advantage (f : Test S) : ℝ :=
  |(((challenge key true).bind f) true).toReal - (((challenge key false).bind f) true).toReal|


def hybrid (f : View S) (A : Finset Digit) : PMF Bool :=
  (𝒰 S.Book).bind fun T =>
    (𝒰 (Digit → Column S)).bind fun x =>
    (samplePi (ι := Digit) (samplePi (ι := S.G) key)).eval.bind fun r =>
      f T (columns (S := S) (S.publicMatrices.read T) A x r) r

def test (f : View S) (A : Finset Digit) (a : Digit) : Test S :=
  fun C => (𝒰 S.Book).bind fun T =>
    (𝒰 (Digit → Column S)).bind fun x =>
    (samplePi (ι := Digit) (samplePi (ι := S.G) key)).eval.bind fun r =>
      f (S.publicMatrices.write T C.1)
        (Function.update (columns (S := S) C.1 A x r) a C.2) r

variable [Fintype S.SK]

theorem test_real (f : View S) (A : Finset Digit) (a : Digit) (hf : Blind f a) :
    (challenge key true).bind (test key f A a) = hybrid key f (insert a A) := by
  simp only [challenge, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def, test, hybrid]
  conv => rhs; rw [Grouped.Slice.sample S.publicMatrices, PMF.bind_comm]
  simp only [Grouped.Slice.read_write]
  refine congrArg _ (funext fun B => ?_)
  rw [bind_comm_two]
  refine congrArg _ (funext fun T => congrArg _ (funext fun x => ?_))
  conv => rhs; rw [samplePi_resample _ a]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => congrArg _ (funext fun t => ?_))
  rw [hf]
  have hc : columns (S := S) B (insert a A) x (Function.update r a t) =
      Function.update (columns (S := S) B A x r) a (honest (S := S) B t) := by
    funext i
    by_cases h : i = a
    · subst i; simp [columns]
    · simp [columns,h]
  rw [hc]

omit [Fintype S.SK] in
theorem test_uniform (f : View S) (A : Finset Digit) (a : Digit) (ha : a ∉ A) :
    (challenge key false).bind (test key f A a) = hybrid key f A := by
  simp only [challenge, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, test, hybrid]
  conv => rhs; rw [Grouped.Slice.sample S.publicMatrices, PMF.bind_comm]
  simp only [Grouped.Slice.read_write]
  refine congrArg _ (funext fun B => ?_)
  rw [bind_comm_two]
  refine congrArg _ (funext fun T => ?_)
  conv => rhs; rw [uniform_resample a]
  refine congrArg _ (funext fun x => congrArg _ (funext fun v =>
    congrArg _ (funext fun r => ?_)))
  have hc : columns (S := S) B A (Function.update x a v) r =
      Function.update (columns (S := S) B A x r) a v := by
    funext i
    by_cases h : i = a
    · subst i; simp [columns,ha]
    · simp [columns,h]
  rw [hc]

theorem step (f : View S) (A : Finset Digit) (a : Digit) (ha : a ∉ A) (hf : Blind f a) :
    |(hybrid key f (insert a A) true).toReal - (hybrid key f A true).toReal| =
      advantage key (test key f A a) := by
  rw [advantage, test_real key f A a hf, test_uniform key f A a ha]
end

section
open Finset
variable (key : ProbComp S.SK) (f : View S)

def gap (A B : Finset Digit) :=
  |(hybrid key f A true).toReal - (hybrid key f B true).toReal|

def chain (B : Finset Digit) : List Digit → ℝ
  | [] => 0
  | a :: l => advantage key (test key f (B ∪ l.toFinset) a) + chain B l

/-- The list orders the tests. Neither calls nor work are implicit in the
advantages. Each test uses an independent challenge at its own position. -/
theorem telescope [Fintype S.SK] (B : Finset Digit) (l : List Digit) (hd : l.Nodup)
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

theorem sender [Fintype S.SK] (a : Digit) (hf : ∀ j, j ≠ a → Blind f j) :
    gap key f univ {a} ≤ chain key f {a} (univ.erase a).toList := by
  have h := telescope key f {a} (univ.erase a).toList (nodup_toList _) (by
    intro j hj
    have hj' := (mem_erase.mp (mem_toList.mp hj)).1
    exact ⟨by simp [hj'], hf j hj'⟩)
  rw [toList_toFinset, singleton_union, insert_erase (mem_univ a)] at h
  exact h

theorem honest_switch [Fintype S.SK] (a : Digit) (hf : Blind f a) :
    gap key f {a} ∅ = advantage key (test key f ∅ a) := by
  have h := step key f ∅ a (notMem_empty _) hf
  rw [insert_empty_eq] at h
  exact h

/-- Relabel each group independently so the same column a carries that
group's chosen key. -/
def permute (S : Suite) (b : S.G → Digit) (a : Digit) {X : Type} :
    (Digit → S.G → X) ≃ (S.CellIndex → X) where
  toFun f j := f (Equiv.swap a (b j.1) j.2) j.1
  invFun f t i := f (i,Equiv.swap a (b i) t)
  left_inv f := by funext t i; simp
  right_inv f := by funext j; simp

theorem selected_column (b : S.G → Digit) (a : Digit) (B : Public S)
    (x : Digit → Column S) (r : Digit → Coin S) (j : S.CellIndex) :
    permute S b a (columns (S := S) B {a} x r) j =
      if j.2 = b j.1 then S.pub (B j.1) (r a j.1) else permute S b a x j := by
  have he : Equiv.swap a (b j.1) j.2 = a ↔ j.2 = b j.1 := by
    rw [← Equiv.eq_symm_apply]; simp
  simp [permute, columns, honest, he, ite_apply]
  split <;> simp_all


end
section
open Cslib.Probability.PMF
variable (key : ProbComp S.SK) (r : S.TapeR) (a : Digit)
  (run : S.Book → S.KeysMsg → S.TapeR → PMF Bool)

/-- The selected secret is locally generated. The unselected secrets
are never supplied to the caller, on either side of the reduction. -/
def initial : View S :=
  fun T K y => (𝒰 S.KeysMsg).bind fun k => (𝒰 S.Masks).bind fun u =>
    run (program k u T (permute S r.choice a K)) k (restored {r with secret := y a} k u)

theorem blind_other {j : Digit} (hj : j ≠ a) : Blind (initial r a run) j := by
  intro T K y t
  simp only [initial, Function.update_of_ne (Ne.symm hj)]

def original :=
  (samplePi (ι := S.G) key).eval.bind fun kc =>
  (𝒰 S.Book).bind fun T => (𝒰 (S.G → Pad)).bind fun z =>
  (𝒰 (S.G → Pad)).bind fun l =>
    let t := {r with secret := kc,z,l}
    run T (firstPacket T t) t

variable [Fintype S.SK]

theorem initial_law (hp : ∀ z : Pad, z + z = 0) :
    hybrid key (initial r a run) {a} = original key r run := by
  have marg {α : Type} (f : Coin S → PMF α) :
      ((samplePi (ι := Digit) (samplePi (ι := S.G) key)).eval.bind fun y => f (y a)) =
        (samplePi (ι := S.G) key).eval.bind f := by
    rw [samplePi_resample _ a]
    simp [PMF.bind_const]
  have hcol (T : S.Book) (x : Digit → Column S) (y : Digit → Coin S) :
      permute S r.choice a (columns (S := S) (S.publicMatrices.read T) {a} x y) =
        chosen r (permute S r.choice a x) (publicKeys T {r with secret := y a}) := by
    funext j
    exact selected_column r.choice a (S.publicMatrices.read T) x y j
  unfold original hybrid
  have hraw : original key r run =
      (samplePi (ι := S.G) key).eval.bind fun kc =>
        (𝒰 S.Book).bind fun T => (𝒰 S.KeysMsg).bind fun k => (𝒰 S.Masks).bind fun u =>
        (𝒰 S.CellKeys).bind fun K =>
          run (program k u T (chosen r K (publicKeys T {r with secret := kc}))) k
            (restored {r with secret := kc} k u) :=
    congrArg (PMF.bind (samplePi (ι := S.G) key).eval)
      (funext fun kc => first_pmf {r with secret := kc} hp run)
  unfold original at hraw
  rw [hraw]
  rw [PMF.bind_comm (samplePi (ι := S.G) key).eval]
  refine congrArg _ (funext fun T => ?_)
  simp only [initial,hcol]
  conv => lhs; arg 2; ext x; rw [marg (fun kc =>
    (𝒰 S.KeysMsg).bind fun k => (𝒰 S.Masks).bind fun u =>
      run (program k u T (chosen r (permute S r.choice a x) (publicKeys T {r with secret := kc})))
        k (restored {r with secret := kc} k u))]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun kc => ?_)
  rw [bind_comm_two]
  refine congrArg _ (funext fun k => congrArg _ (funext fun u => ?_))
  exact uniformOfFintype_bind_bijective (permute S r.choice a).bijective (fun _ => rfl)


theorem sender_switch (hp : ∀ z : Pad, z + z = 0) :
    |(hybrid key (initial r a run) Finset.univ true).toReal -
      (original key r run true).toReal| ≤
        chain key (initial r a run) {a} (Finset.univ.erase a).toList := by
  rw [← initial_law key r a run hp]
  exact sender key (initial r a run) a fun _ hj => blind_other r a run hj

end
end Switch
end QromOT.BatchOT.Grouped.Eight.Suite
