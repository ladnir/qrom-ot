import EchoOT.Compressed.AsymCheck38
import EchoOT.Compressed.AsymShape38
import EchoOT.BatchOT.Global.M7SampleCoeffWord

/-! # Uniform indexed coefficient reads for the growing binary matrices -/
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Coeff
open Cslib EchoOT.BatchOTq Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT.FS.Asym.Narrow
open Overlay.Sender.Delivery (branchBit)
private def coeffBitEquiv : ZMod 2 ≃ Bool where
  toFun := branchBit
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> decide

def matrixOrder (m n : ℕ) : Matrix.Seed m n ≃ BitString (m * n) where
  toFun x := BitCode.unblock fun i j => coeffBitEquiv (x i j)
  invFun b i j := coeffBitEquiv.symm (BitCode.block b i j)
  left_inv x := by
    funext i j
    simp only [BitCode.block_unblock,Equiv.symm_apply_apply]
  right_inv b := by
    simp only [Equiv.apply_symm_apply,BitCode.unblock_block]

theorem matrixOrder_at {m n : ℕ} (v : Matrix.Seed m n) (j : Fin m) (r : Fin n) :
    matrixOrder m n v (finProdFinEquiv (j,r)) = branchBit (v j r) := by
  change BitCode.block (BitCode.unblock (fun a b => coeffBitEquiv (v a b))) j r =
    branchBit (v j r)
  rw [BitCode.block_unblock]; rfl

theorem matrixWord_at {m n : ℕ} (v : Matrix.Seed m n) (j : Fin m) (r : Fin n) :
    (List.ofFn (matrixOrder m n v)).getD (j.val * n + r.val) false = branchBit (v j r) := by
  rw [show j.val * n + r.val = (finProdFinEquiv (j,r)).val by simp [Nat.add_comm,Nat.mul_comm]]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (finProdFinEquiv (j,r)).isLt), List.getElem_ofFn, matrixOrder_at]

theorem paddedMatrixWord_at {m n W : ℕ} (hfit : m * n ≤ W)
    (v : Matrix.Seed m n) (j : Fin m) (r : Fin n) :
    (List.ofFn (BitCode.padBits W (matrixOrder m n v))).getD (j.val * n + r.val) false =
      branchBit (v j r) := by
  let i : Fin (m * n) := finProdFinEquiv (j,r)
  rw [show j.val * n + r.val = (Fin.castLE hfit i).val by simp [i,Nat.add_comm,Nat.mul_comm]]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt.trans_le hfit), List.getElem_ofFn]
  change (if h : i.val < m * n then matrixOrder m n v ⟨i.val,h⟩ else false) = _
  rw [dite_eq_left i.isLt]
  exact matrixOrder_at v j r

theorem outputBit_at (batch : ℕ → ℕ) (k : ℕ) (v : Matrix.Seed (batch k) k)
    (j : Fin (batch k)) (r : Fin (batch k + k)) :
    outputBit batch (k,List.ofFn (matrixOrder _ _ v),j.val,r.val) =
      branchBit ((Matrix.family (batch k) k).map v
        (Pi.single (finSumFinEquiv.symm r) 1) j) := by
  change outputBit batch (k,List.ofFn (matrixOrder _ _ v),j.val,r.val) =
    branchBit (Matrix.B v (Pi.single (finSumFinEquiv.symm r) 1) j)
  change (if r.val < batch k then j.val == r.val else
    (List.ofFn (matrixOrder _ _ v)).getD (j.val * k + (r.val - batch k)) false) = _
  split
  · rename_i hr
    let i : Fin (batch k) := ⟨r.val,hr⟩
    have he : finSumFinEquiv.symm r = .inl i := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rfl
    rw [he,Matrix.B_apply]
    simp only [Matrix.Ut_basis,Pi.single_apply,Sum.inl.injEq,reduceCtorEq,ite_false,mul_zero,
      Finset.sum_const_zero,add_zero]
    by_cases e : j = i
    · simp [e,i,branchBit]
    · have hv : j.val ≠ r.val := fun he => e (Fin.ext he)
      simp [e,hv,branchBit]
  · rename_i hr
    let i : Fin k := ⟨r.val - batch k, by omega⟩
    have he : finSumFinEquiv.symm r = .inr i := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change r.val = batch k + (r.val - batch k)
      omega
    rw [he,Matrix.B_apply]
    have hs : (∑ l, v j l * (Pi.single (Sum.inr i) 1 : (Fin (batch k) ⊕ Fin k) → ZMod 2) (Sum.inr l)) = v j i := by
      classical
      simp [Pi.single_apply, mul_ite]
    simp only [Matrix.Ut_basis,Pi.single_apply,reduceCtorEq,ite_false,zero_add] at hs ⊢
    rw [hs]
    exact matrixWord_at v j i

open scoped Classical in
theorem checkBit_at (rows checks : ℕ → ℕ) (k W : ℕ) (v : Check.Seed (rows k) (checks k))
    (j : Fin (checks k)) (r : Fin (rows k))
    (hfit : checks k * Check.size (rows k) (checks k) ≤ W) :
    checkBit (fun k => Check.size (rows k) (checks k))
      (k,List.ofFn (BitCode.padBits W (matrixOrder _ _ v)),j.val,r.val) =
      branchBit (Separation.col (Check.pack (rows k) (checks k))
        (Check.points (rows k) (checks k)) (Check.words (rows k) (checks k) v) j r) := by
  rw [Check.coeff]
  exact paddedMatrixWord_at hfit v j (Check.ix (rows k) (checks k) r)

theorem tweakWord_at (width : ℕ → ℕ) (k W : ℕ) (v : Fin (width k) → ZMod 2)
    (hfit : width k ≤ W) :
    tweakWord width (k,List.ofFn (BitCode.padBits W (fun i => branchBit (v i)))) =
      List.ofFn (fun i : Fin (width k + 1) => branchBit (Fin.cons (α := fun _ => ZMod 2) 0 v i)) := by
  rw [List.ofFn_succ]
  unfold tweakWord
  congr 1
  apply List.ext_getElem
  · simp [List.length_ofFn,hfit]
  intro i hi hj
  simp only [List.getElem_take,List.getElem_ofFn,Fin.cons_succ,BitCode.padBits]
  split
  · rfl
  · simp only [List.length_ofFn] at hj
    contradiction

end EchoOT.BatchOT.FS.Growing38.Coeff
