import EchoOT.Compressed.AsymRegev38
import EchoOT.Compressed.AsymBinary38Words

/-! # Round-trip laws for the row kernel's little-endian bit words -/

set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev

open Cslib EchoOT.BatchOTq Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Asym Asym.Narrow Asym.Narrow.Binary38 Kernel
open Overlay.Sender.Delivery (branchBit bitBranch branchBit_bitBranch)

theorem lowBits_mod (t v : ℕ) : BitString.lowBits t (v % 2 ^ t) = BitString.lowBits t v := by
  rw [BitString.lowBits_eq_ofFn,BitString.lowBits_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Nat.testBit_mod_two_pow,i.isLt,decide_true,Bool.true_and]

theorem value_lowBits (t v : ℕ) : ofBits (BitString.lowBits t v) = v % 2 ^ t := by
  rw [← lowBits_mod t v]
  exact ofBits_lowBits (Nat.mod_lt _ (pow_pos (by decide) _))

private theorem ofBits_take (v : W) (n : ℕ) :
    ofBits (v.take n) = ofBits v % 2 ^ n := by
  by_cases h : n ≤ v.length
  · have he := ofBits_append (v.take n) (v.drop n)
    rw [List.take_append_drop,List.length_take,min_eq_left h] at he
    have hb := ofBits_lt_two_pow (v.take n)
    rw [List.length_take,min_eq_left h] at hb
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  · have hh : v.length ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [List.take_of_length_le hh, Nat.mod_eq_of_lt
      ((ofBits_lt_two_pow v).trans_le (Nat.pow_le_pow_right (by decide) hh))]

private theorem ofBits_drop (v : W) (n : ℕ) :
    ofBits (v.drop n) = ofBits v / 2 ^ n := by
  by_cases h : n ≤ v.length
  · have he := ofBits_append (v.take n) (v.drop n)
    rw [List.take_append_drop,List.length_take,min_eq_left h] at he
    have hb := ofBits_lt_two_pow (v.take n)
    rw [List.length_take,min_eq_left h] at hb
    rw [he,Nat.add_mul_div_left _ _ (pow_pos (by decide) _),Nat.div_eq_of_lt hb,zero_add]
  · have hh : v.length ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [List.drop_of_length_le hh,Nat.div_eq_of_lt
      ((ofBits_lt_two_pow v).trans_le (Nat.pow_le_pow_right (by decide) hh))]
    rfl

theorem atWord_value (v : W) (t i : ℕ) :
    atWord v t i = (ofBits v / 2 ^ (i * t)) % 2 ^ t := by
  rw [atWord,ofBits_take,ofBits_drop]

theorem atWord_coin {m : ℕ} (x : Bits m) (t i : ℕ) :
    atWord (coin x) t i = atWord (raw x) t i := by
  rw [atWord_value,atWord_value,coin,ofBits_bits]

theorem atBit_getD (v : W) (i : ℕ) : atBit v i = (v.getD i false).toNat := by
  have hg : (v.drop i).getD 0 false = v.getD i false := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
  rw [← hg]
  unfold atBit
  cases v.drop i <;> rfl

theorem atBit_coin {m : ℕ} (x : Bits m) (i : ℕ) : atBit (coin x) i = atBit (raw x) i := by
  rw [show atBit (coin x) i = atWord (coin x) 1 i by unfold atBit atWord; rw [Nat.mul_one],
    atWord_coin,show atWord (raw x) 1 i = atBit (raw x) i by unfold atBit atWord; rw [Nat.mul_one]]

theorem atBit_raw {m : ℕ} (x : Bits m) (j : Fin m) : atBit (raw x) j.val = (x j).val := by
  rw [atBit_getD,show raw x = List.ofFn (fun i => branchBit (x i)) from code_bits _,
    List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]
  generalize x j = b
  fin_cases b <;> rfl

/-- Reading a coefficient recovers the residue written in its little-endian block. -/
theorem atWord_emit {m t : ℕ} (ht : 0 < t) (f : ℕ → ℕ) (j : Fin m) :
    atWord (raw (fun i : Fin (m * t) => bitBranch (emit (f (i.val / t)) t i.val))) t j.val =
      f j.val % 2 ^ t := by
  rw [atWord]
  have hs : ((raw (fun i : Fin (m * t) => bitBranch (emit (f (i.val / t)) t i.val))).drop
      (j.val * t)).take t = BitString.lowBits t (f j.val) := by
    rw [show raw (fun i : Fin (m * t) => bitBranch (emit (f (i.val / t)) t i.val)) =
        List.ofFn (fun i : Fin (m * t) => branchBit (bitBranch (emit (f (i.val / t)) t i.val))) from code_bits _]
    simp only [branchBit_bitBranch]
    have hj := Nat.mul_le_mul_right t j.isLt
    rw [Nat.succ_mul] at hj
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,List.length_ofFn,BitString.length_lowBits]
      omega
    · intro i hi hi'
      have hiT : i < t := lt_of_lt_of_le hi (List.length_take_le _ _)
      simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,emit]
      rw [Nat.add_comm (j.val * t) i,Nat.mul_comm j.val t,Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt hiT,zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hiT,List.getD_eq_getElem _ _ hi']
  rw [hs,value_lowBits]


theorem raw_length {m : ℕ} (x : Bits m) : (raw x).length = m := by
  rw [raw,List.length_ofFn,code_width]

theorem atWord_emit_of_size {m t s : ℕ} (ht : 0 < t) (hs : s = m * t) (f : ℕ → ℕ) (j : Fin m) :
    atWord (raw (fun i : Fin s => bitBranch (emit (f (i.val / t)) t i.val))) t j.val =
      f j.val % 2 ^ t := by
  subst s
  exact atWord_emit ht f j

theorem atWord_append_left (u v : W) (t j : ℕ) (h : j * t + t ≤ u.length) :
    atWord (u ++ v) t j = atWord u t j := by
  unfold atWord
  rw [List.drop_append_of_le_length (by omega : j * t ≤ u.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem atWord_append_right (u v : W) (t j d : ℕ) (h : u.length = d * t) :
    atWord (u ++ v) t (d + j) = atWord v t j := by
  unfold atWord
  rw [Nat.add_mul,← List.drop_drop,List.drop_left' h]

theorem ct_raw (k : ℕ) (c : CT k) :
    List.ofFn ((ctCode k).enc c) = raw c.1 ++ (raw c.2.1 ++ raw c.2.2) := by
  change List.ofFn (Fin.append ((bitsCode (uSize k)).enc c.1)
    (Fin.append ((bitsCode (vSize k)).enc c.2.1) ((bitsCode (vSize k)).enc c.2.2))) = _
  rw [List.ofFn_fin_append,List.ofFn_fin_append]
  rfl

private theorem headSize_mul (k : ℕ) : uSize k = (2 * n k * label k) * width k := by
  simp only [uSize,vSize,Nat.mul_assoc]

theorem ct_head (k : ℕ) (c : CT k) (j : ℕ) (hj : j < 2 * n k * label k) :
    atWord (List.ofFn ((ctCode k).enc c)) (width k) j = atWord (raw c.1) (width k) j := by
  rw [ct_raw]
  apply atWord_append_left
  rw [raw_length,headSize_mul,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hj

theorem ct_tail (k : ℕ) (c : CT k) (b : Bool) (j : Fin (label k)) :
    atWord (List.ofFn ((ctCode k).enc c)) (width k) (2 * n k * label k + slot k b j.val) =
      atWord (raw (bif b then c.2.2 else c.2.1)) (width k) j.val := by
  rw [ct_raw,atWord_append_right _ _ _ _ _ ((raw_length c.1).trans (headSize_mul k))]
  cases b
  · simp only [slot,Bool.cond_false,zero_add]
    apply atWord_append_left
    rw [raw_length,vSize,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  · change atWord (raw c.2.1 ++ raw c.2.2) (width k) (label k + j.val) = _
    exact atWord_append_right _ _ _ _ _ (raw_length c.2.1)

end EchoOT.BatchOT.FS.Growing38.Regev
