import QromOT.Regev.Read
import QromOT.Regev.Phase

/-! # Recovering arithmetic coefficients from the serialized row -/
noncomputable section
namespace QromOT.BatchOT.FS.Growing
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal
open Filter
open Asym Asym.Narrow
open Turing.MultiTapeTM ComputableInPolyTime

namespace Regev
open Finset
open Kernel (raw coin setup)
open Overlay.Sender.Delivery (branchBit bitBranch)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem sum_range (f : ℕ → ℕ) (m : ℕ) :
    sumRange ((List.range m).map f) = ∑ i ∈ range m, f i := by
  unfold sumRange
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp

theorem atBit_le (v : Kernel.W) (i : ℕ) : atBit v i ≤ 1 := by
  rw [atBit_getD]
  cases v.getD i false <;> decide

theorem positive (k : ℕ) : 0 < width k := by unfold width; omega

variable (k : ℕ) (A : Bits (aSize k)) (ξ : Bits (kcSize k)) (z : Bits (ecSize k))

def entry (i j : ℕ) := atWord (setup k A) (width k) (i * n k + j)
def secret (j : ℕ) := atWord (coin ξ) (width k) j
def errorInt (i : ℕ) := readError k (coin ξ) i

/-- Even a worst-case tape, including timeout, decodes to a bounded signed error. -/
theorem errorInt_bound (i : ℕ) : |errorInt k ξ i| ≤ 4 * ((k : ℤ) + 1)^2 + 3 := by
  have h := Cslib.Probability.mem_support_sampleZ_abs_sub_le (GaussianSampler.input k)
    (by simp only [GaussianSampler.input]; positivity)
    (GaussianSampler.draw_mem_support k (slice (coin ξ)
      (n k * width k + i * GaussianSampler.tape k) (GaussianSampler.tape k)))
  change |(errorInt k ξ i : ℝ) - _| ≤ _ at h
  simp only [GaussianSampler.input, Rat.cast_zero, sub_zero, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Nat.cast_add, Nat.cast_one,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (k + 1))] at h
  have hh : |(errorInt k ξ i : ℝ)| ≤ 4 * ((k : ℝ) + 1)^2 + 3 := by linarith only [h]
  exact_mod_cast hh

def selection (s i : ℕ) := atBit (coin z) (s * samples k + i)
def sampleValue (i : ℕ) :=
  (∑ j ∈ range (n k), entry k A i j * secret k ξ j) + (errorInt k ξ i % ((2 ^ width k : ℕ) : ℤ)).toNat

theorem pub_at (i : ℕ) (hi : i < samples k) :
    atWord (raw (scheme.pub k A ξ)) (width k) i = sampleValue k A ξ i % (2 ^ width k) := by
  have hx : scheme.pub k A ξ = (fun a : Fin (samples k * width k) =>
      bitBranch (emit (sampleValue k A ξ (a.val / width k)) (width k) a.val)) := by
    funext a
    change bitBranch (pub (k,setup k A,coin ξ,a.val)) = _
    simp only [pub,keyDot,dot,sum_range,sampleValue,entry,secret,errorInt]
  rw [hx]
  exact atWord_emit (positive k) (sampleValue k A ξ) (⟨i,hi⟩ : Fin (samples k))

def tailValue (K : Bits (keySize k)) (l : Bits (label k)) (b : Bool) (j : ℕ) :=
  (∑ i ∈ range (samples k), atWord (raw K) (width k) i * selection k z (slot k b j) i) +
    atBit (raw l) j * (2 ^ width k / 2)

theorem body_at (b : ZMod 2) (K : Bits (keySize k)) (l : Bits (label k)) (j : Fin (label k)) :
    atWord (raw (scheme.body k b K l z)) (width k) j.val =
      tailValue k z K l (branchBit b) j.val % 2 ^ width k := by
  have hx : scheme.body k b K l z = (fun a : Fin (label k * width k) =>
      bitBranch (emit (tailValue k z K l (branchBit b) (a.val / width k)) (width k) a.val)) := by
    funext a
    change bitBranch (body (k,branchBit b,raw K,raw l,coin z,a.val)) = _
    simp only [body,bodyDot,dot,sum_range,tailValue,selection]
  rw [hx]
  exact atWord_emit (positive k) (tailValue k z K l (branchBit b)) j

def headValue (d : ℕ) :=
  ∑ i ∈ range (samples k), entry k A i (d % n k) * selection k z (d / n k) i

theorem slot_lt (b : Bool) (j : Fin (label k)) : slot k b j.val < 2 * label k := by
  cases b <;> simp only [slot,Bool.cond_false,Bool.cond_true] <;> omega

theorem loc_lt (b : Bool) (j : Fin (label k)) (i : ℕ) (hi : i < n k) :
    slot k b j.val * n k + i < 2 * n k * label k := by
  calc
    _ < (slot k b j.val + 1) * n k := by rw [Nat.succ_mul]; omega
    _ ≤ 2 * label k * n k := Nat.mul_le_mul_right _ (slot_lt k b j)
    _ = _ := by ring

theorem head_at (b : Bool) (j : Fin (label k)) (i : ℕ) (hi : i < n k) :
    atWord (raw (scheme.head k A z)) (width k) (slot k b j.val * n k + i) =
      (∑ h ∈ range (samples k), entry k A h i * selection k z (slot k b j.val) h) % 2 ^ width k := by
  have hx : scheme.head k A z = (fun a : Fin (uSize k) =>
      bitBranch (emit (headValue k A z (a.val / width k)) (width k) a.val)) := by
    funext a
    change bitBranch (head (k,setup k A,coin z,a.val)) = _
    simp only [head,headDot,dot,sum_range,headValue,entry,selection]
  have hs : uSize k = 2 * n k * label k * width k := by unfold uSize vSize; ring
  rw [hx]
  refine (atWord_emit_of_size (positive k) hs (headValue k A z)
    ⟨_,loc_lt k b j i hi⟩).trans ?_
  have hn : 0 < n k := Nat.succ_pos _
  change headValue k A z (slot k b j.val * n k + i) % _ = _
  unfold headValue
  rw [Nat.add_comm (slot k b j.val * n k),Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ hn,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,zero_add]

def ct (K : ZMod 2 → Bits (keySize k)) (l : ZMod 2 → Bits (label k)) : CT k :=
  (scheme.head k A z,scheme.body k 0 (K 0) (l 0) z,scheme.body k 1 (K 1) (l 1) z)

theorem tail_at (K : ZMod 2 → Bits (keySize k)) (l : ZMod 2 → Bits (label k))
    (b : ZMod 2) (j : Fin (label k)) :
    atWord (List.ofFn ((ctCode k).enc (ct k A z K l))) (width k)
      (2 * n k * label k + slot k (branchBit b) j.val) =
    tailValue k z (K b) (l b) (branchBit b) j.val % 2 ^ width k := by
  rw [ct_tail]
  fin_cases b
  · exact body_at k z 0 (K 0) (l 0) j
  · exact body_at k z 1 (K 1) (l 1) j

end Regev

end QromOT.BatchOT.FS.Growing
