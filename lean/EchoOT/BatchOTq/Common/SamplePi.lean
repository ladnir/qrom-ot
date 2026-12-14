module

public import EchoOT.BatchOTq.Receiver.Rows.Hiding
public import EchoOT.BatchOT.Sender.Proofs.Lattice

/-!
# Key coins of both branches, split by branch

The coins of every row and branch, drawn by `samplePi`, split by the vendored `branchEquiv b` into
the coins of the branch `bᵢ` and those of the branch `bᵢ + 1`. Step 1 of the sender's chain
(`Sender/Prog/Step1.lean`) restricts them to branch `b` (`samplePi_branch`); step 3
(`Sender/Key/Step.lean`) relabels them (`samplePi_relabel`). Both are stated here, on shared
helpers.

## Main results

* `samplePi_prod_branchEquiv`, `samplePi_sum_eval`: the law of the coins, split.
* `samplePi_branch`: the coins of branch `b` have the law of the coins of every row.
* `samplePi_relabel`: the coins of branch `b` with fresh coins on the other branch have the law of
  the coins of both branches.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open Cslib
open EchoOT.BatchOT.CorruptSender.Proofs (branchEquiv)

section Branch

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (S : ProbComp α) (b : ι → ZMod 2)

omit [DecidableEq ι] [Fintype α] in
/-- The law of the key coins of both branches, split by `branchEquiv b`. -/
theorem samplePi_prod_branchEquiv (u w : ι → α) :
    ∏ p, S.eval ((branchEquiv b).symm (u, w) p) = (∏ i, S.eval (u i)) * ∏ i, S.eval (w i) := by
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : ∀ a, S.eval ((branchEquiv b).symm (u, w) (i, a)) =
      if a = b i then S.eval (u i) else S.eval (w i) := fun a => by
    change S.eval (if a = b i then u i else w i) = _
    split_ifs <;> rfl
  simp only [this]
  exact prod_zmod2_ite _ _ _

/-- The weights of independent draws sum to `1`. -/
theorem samplePi_sum_eval : ∑ w : ι → α, ∏ i, S.eval (w i) = 1 := by
  have h := (samplePi (ι := ι) S).eval.tsum_coe
  rw [tsum_fintype] at h
  simpa only [Receiver.Rows.samplePi_eval] using h

/-- **The key coins of branch `b`**: drawn for both branches of every row, their restriction to
branch `bᵢ` has the law of the key coins drawn for every row. -/
theorem samplePi_branch {β : Type} (F : (ι → α) → PMF β) :
    (samplePi (ι := ι × ZMod 2) S).eval.bind (fun k => F (fun i => k (i, b i))) =
      (samplePi (ι := ι) S).eval.bind F := by
  classical
  ext x
  simp only [PMF.bind_apply, tsum_fintype, Receiver.Rows.samplePi_eval]
  rw [← (branchEquiv (X := α) b).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hres : ∀ w : ι → α, (fun i => (branchEquiv b).symm (u, w) (i, b i)) = u := fun w =>
    funext fun i => ite_eq_left rfl
  simp only [samplePi_prod_branchEquiv, hres]
  calc ∑ w : ι → α, (∏ i, S.eval (u i)) * (∏ i, S.eval (w i)) * F u x
      = (∏ i, S.eval (u i)) * F u x * ∑ w : ι → α, ∏ i, S.eval (w i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by rw [samplePi_sum_eval, mul_one]

/-- **Relabelling the key coins.** Draw coins `kc` for every row and coins `k` for every row and
branch; the coins that take branch `bᵢ` from `k` and the other branch from `kc` have the law of the
key coins of both branches. -/
theorem samplePi_relabel {β : Type} (F : (ι × ZMod 2 → α) → PMF β) :
    (samplePi (ι := ι) S).eval.bind (fun kc => (samplePi (ι := ι × ZMod 2) S).eval.bind fun k =>
        F ((branchEquiv b).symm (fun i => k (i, b i), kc))) =
      (samplePi (ι := ι × ZMod 2) S).eval.bind F := by
  classical
  ext x
  simp only [PMF.bind_apply, tsum_fintype, Receiver.Rows.samplePi_eval]
  have hres : ∀ u w : ι → α, (fun i => (branchEquiv b).symm (u, w) (i, b i)) = u := fun u w =>
    funext fun i => ite_eq_left rfl
  have hin : ∀ kc : ι → α, ∑ k : ι × ZMod 2 → α, (∏ p, S.eval (k p)) *
      F ((branchEquiv b).symm (fun i => k (i, b i), kc)) x =
      ∑ u : ι → α, (∏ i, S.eval (u i)) * F ((branchEquiv b).symm (u, kc)) x := by
    intro kc
    rw [← (branchEquiv (X := α) b).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [samplePi_prod_branchEquiv, hres]
    calc ∑ w : ι → α, (∏ i, S.eval (u i)) * (∏ i, S.eval (w i)) *
          F ((branchEquiv b).symm (u, kc)) x
        = (∏ i, S.eval (u i)) * F ((branchEquiv b).symm (u, kc)) x *
            ∑ w : ι → α, ∏ i, S.eval (w i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by rw [samplePi_sum_eval, mul_one]
  simp only [hin]
  rw [← (branchEquiv (X := α) b).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [samplePi_prod_branchEquiv]
  ring

end Branch

end EchoOT.BatchOTq
