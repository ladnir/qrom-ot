import EchoOT.BatchOT.Global.M7SampleCoeff
import EchoOT.Compressed.AsymShape38
import EchoOT.Compressed.AsymBinary38Words

/-! # Coefficient words for the growing shape -/
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Coeff
open Cslib EchoOT.BatchOTq Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT.FS.Asym.Narrow
open Overlay.Sender.Delivery (branchBit)

theorem bitsCode_width (m : ℕ) : (bitsCode m).width = m := by
  change m * 1 = m
  exact Nat.mul_one m

theorem gridCode_width (r m : ℕ) : (gridCode r m).width = r * m := by
  rw [gridCode, BitCode.pi_width, bitsCode_width]

private theorem unblockWords {m n : ℕ} (f : Fin m → Fin n → Bool) :
    List.ofFn (BitCode.unblock f) = ((List.ofFn f).map List.ofFn).flatten := by
  rw [List.ofFn_mul,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val * n + j.val, by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    omega⟩ : Fin (m*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp [Nat.mul_comm,Nat.add_comm]
  rw [h]
  simp [BitCode.unblock]

theorem gridWord {r m : ℕ} (v : Matrix.Seed r m) :
    List.ofFn ((gridCode r m).enc v) = List.ofFn (matrixOrder r m v) := by
  change List.ofFn (BitCode.unblock (fun i => (bitsCode m).enc (v i))) =
    List.ofFn (BitCode.unblock (fun i j => branchBit (v i j)))
  have left : List.ofFn (BitCode.unblock (fun i => (bitsCode m).enc (v i))) = _ :=
    unblockWords (fun i => (bitsCode m).enc (v i))
  have right : List.ofFn (BitCode.unblock (fun i j => branchBit (v i j))) = _ :=
    unblockWords (fun i j => branchBit (v i j))
  rw [left,right,List.map_ofFn,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change List.ofFn ((bitsCode m).enc (v i)) = List.ofFn (fun j : Fin m => branchBit (v i j))
  exact Binary38.code_bits (v i)

theorem encodedOutput {k : ℕ} (v : Matrix.Seed (n k) k) (j : Fin (n k)) (r : Fin (rows k)) :
    outputBit n (k,List.ofFn ((gridCode (n k) k).enc v),j.val,r.val) =
      branchBit (outRow k v j r) := by
  rw [gridWord]
  exact outputBit_at n k v j r

theorem padWord {m w : ℕ} (hw : m ≤ w) (x : Fin m → Bool) :
    List.ofFn (BitCode.padBits w x) = List.ofFn x ++ List.replicate (w - m) false := by
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le hw]
  · intro j hj hj'
    rw [List.getElem_ofFn]
    by_cases h : j < m
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using h)]
      simp [BitCode.padBits,h]
    · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt h)]
      simp [BitCode.padBits,h]

theorem extendWord {X : Type} {w : ℕ} (c : BitCode X) (h : c.width ≤ w) (x : X) :
    List.ofFn (bitVecEquiv w (extend c w x)) =
      List.ofFn (c.enc x) ++ List.replicate (w - c.width) false := by
  rw [extend,Equiv.apply_symm_apply]
  exact padWord h _

theorem encodedCheck {k W : ℕ} (v : Check.Seed (rows k) (checks k))
    (j : Fin (checks k)) (r : Fin (rows k)) (hfit : checks k * Check.size (rows k) (checks k) ≤ W) :
    checkBit (fun k => Check.size (rows k) (checks k))
      (k,List.ofFn (bitVecEquiv W (extend (gridCode (checks k) (Check.size (rows k) (checks k))) W v)),
        j.val,r.val) = branchBit (column k v j r) := by
  rw [extendWord _ ((gridCode_width _ _).trans_le hfit), gridWord,gridCode_width,
    ← padWord hfit]
  exact paddedMatrixWord_at hfit v j (Check.ix _ _ r)

theorem encodedTweak {k W : ℕ} (v : Bits (tail k)) (hfit : tail k ≤ W) :
    tweakWord tail (k,List.ofFn (bitVecEquiv W (extend (bitsCode (tail k)) W v))) =
      List.ofFn ((bitsCode (label k)).enc (tweak k v)) := by
  rw [extendWord _ ((bitsCode_width _).trans_le hfit), Binary38.code_bits,
    Binary38.code_bits, bitsCode_width, ← padWord hfit]
  exact tweakWord_at tail k W v hfit

end EchoOT.BatchOT.FS.Growing38.Coeff
