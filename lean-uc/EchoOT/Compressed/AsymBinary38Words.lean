import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import EchoOT.Compressed.AsymShape38

/-! # Binary coefficient word laws for the concrete growing family -/

set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace EchoOT.BatchOT.FS.Asym.Narrow.Binary38

open Cslib EchoOT.BatchOTq Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Overlay.Sender.Delivery (branchBit bitBranch)

open BitCode

private theorem unblock_words {m n : ℕ} (f : Fin m → Fin n → Bool) :
    List.ofFn (unblock f) = ((List.ofFn f).map List.ofFn).flatten := by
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
  simp [unblock]

abbrev code (m : ℕ) := Growing38.bitsCode m

theorem code_width (m : ℕ) : (code m).width = m := Nat.mul_one _

theorem code_bits {m : ℕ} (x : Fin m → ZMod 2) :
    List.ofFn ((code m).enc x) = List.ofFn (fun i => branchBit (x i)) := by
  change List.ofFn (BitCode.unblock fun i => Growing38.bitCode.enc (x i)) = _
  have he : List.ofFn (BitCode.unblock fun i => Growing38.bitCode.enc (x i)) =
      ((List.ofFn (fun i => Growing38.bitCode.enc (x i))).map List.ofFn).flatten :=
    unblock_words (fun i : Fin m => Growing38.bitCode.enc (x i))
  rw [he,List.map_ofFn]
  have hz (z : ZMod 2) : List.ofFn (Growing38.bitCode.enc z) = [branchBit z] := by
    fin_cases z <;> rfl
  rw [show (List.ofFn ∘ fun i => Growing38.bitCode.enc (x i)) =
      List.singleton ∘ (fun i => branchBit (x i)) from funext fun i => hz (x i), ← List.map_ofFn]
  generalize List.ofFn (fun i => branchBit (x i)) = xs
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.flatten_cons,ih]; rfl

theorem code_zero (m : ℕ) :
    List.ofFn ((code m).enc 0) = List.replicate m false := by
  rw [code_bits]
  exact List.ofFn_const _ false

theorem branch_add (a b : ZMod 2) :
    branchBit (a + b) = Bool.xor (branchBit a) (branchBit b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem branch_sub (a b : ZMod 2) :
    branchBit (a - b) = Bool.xor (branchBit a) (branchBit b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem zipOfFn {m : ℕ} (a b : Fin m → Bool) :
    (List.ofFn a).zipWith Bool.xor (List.ofFn b) =
      List.ofFn (fun j => Bool.xor (a j) (b j)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp

theorem code_add {m : ℕ} (a b : Fin m → ZMod 2) :
    (List.ofFn ((code m).enc a)).zipWith Bool.xor (List.ofFn ((code m).enc b)) =
      List.ofFn ((code m).enc (a + b)) := by
  simp only [code_bits,zipOfFn,Pi.add_apply,branch_add]

theorem code_sub {m : ℕ} (a b : Fin m → ZMod 2) :
    (List.ofFn ((code m).enc a)).zipWith Bool.xor (List.ofFn ((code m).enc b)) =
      List.ofFn ((code m).enc (a - b)) := by
  simp only [code_bits,zipOfFn,Pi.sub_apply,branch_sub]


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

theorem padWord_take {m w : ℕ} (hw : m ≤ w) (x : Fin m → Bool) :
    (List.ofFn (BitCode.padBits w x)).take m = List.ofFn x := by
  rw [padWord hw,List.take_left' List.length_ofFn]

theorem padWord_value {m w : ℕ} (hw : m ≤ w) (x : Fin m → Bool) :
    ofBits (List.ofFn (BitCode.padBits w x)) = ofBits (List.ofFn x) := by
  rw [padWord hw,ofBits_append,ofBits_replicate_false,mul_zero,add_zero]

end EchoOT.BatchOT.FS.Asym.Narrow.Binary38
