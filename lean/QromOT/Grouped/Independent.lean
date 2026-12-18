module

public import QromOT.Security.Receiver.Rows.Hiding

/-! # Comparing independent encryption kernels on any finite index type -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped

open Cslib Cslib.Probability QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows
open scoped ENNReal

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    (S : ProbComp X) (f g : ι → X → Y)

def mixture (A : Finset ι) (x : ι → X) (j : ι) :=
  if j ∈ A then g j (x j) else f j (x j)

def joint (A : Finset ι) := (samplePi S).eval.map (mixture f g A)

theorem joint_draw (i : ι) (A : Finset ι) (hi : i ∉ A) (b : Bool) :
    joint S f g (if b then insert i A else A) =
      (samplePi S).eval.bind fun x =>
        (S.eval.map (if b then g i else f i)).map (Function.update (mixture f g A x) i) := by
  unfold joint
  rw [PMF.map, samplePi_resample S i]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.map_comp]
  unfold PMF.map
  refine congrArg _ (funext fun y => ?_)
  refine congrArg PMF.pure (funext fun j => ?_)
  by_cases e : j = i
  · subst j; cases b <;> simp [mixture,hi]
  · cases b <;> simp [mixture,e]

theorem joint_bound (ε : ι → ℝ≥0∞)
    (h : ∀ i, CloseTo (S.eval.map (f i)) (S.eval.map (g i)) (ε i)) (A : Finset ι) :
    CloseTo (joint S f g ∅) (joint S f g A) (∑ i ∈ A, ε i) := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CloseTo.refl _
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,add_comm]
    apply ih.trans
    have h₁ := joint_draw S f g i A hi true
    have h₀ := joint_draw S f g i A hi false
    simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁
    rw [h₀,h₁]
    exact CloseTo.bind_right _ fun x _ => (h i).map _

theorem independent_bound (ε : ι → ℝ≥0∞)
    (h : ∀ i, CloseTo (S.eval.map (f i)) (S.eval.map (g i)) (ε i)) :
    CloseTo ((samplePi S).eval.map fun x i => f i (x i))
      ((samplePi S).eval.map fun x i => g i (x i)) (∑ i, ε i) := by
  have h₀ : mixture f g ∅ = fun x i => f i (x i) := by funext x i; simp [mixture]
  have h₁ : mixture f g Finset.univ = fun x i => g i (x i) := by funext x i; simp [mixture]
  simpa only [joint, h₀, h₁] using joint_bound S f g ε h Finset.univ

end QromOT.BatchOT.Grouped
