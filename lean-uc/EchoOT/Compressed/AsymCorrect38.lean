import EchoOT.Compressed.AsymSound38
import EchoOT.Compressed.AsymRecover38

/-! # Exact correctness of the row implementation including serialized ciphertexts -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal
open Filter
open Asym Asym.Narrow
open Turing.MultiTapeTM ComputableInPolyTime

namespace Regev
open Finset
open Kernel (raw coin setup)
open Overlay.Sender.Delivery (branchBit bitBranch)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (k : ℕ) (A : Bits (aSize k)) (ξ : Bits (kcSize k)) (z : Bits (ecSize k))
  (K : ZMod 2 → Bits (keySize k)) (l : ZMod 2 → Bits (label k))

theorem inner_at (b : ZMod 2) (j : Fin (label k)) :
    decDot (k,branchBit b,coin ξ,List.ofFn ((ctCode k).enc (ct k A z K l)),j.val) =
      ∑ i ∈ range (n k), secret k ξ i *
        ((∑ h ∈ range (samples k), entry k A h i * selection k z (slot k (branchBit b) j.val) h)
          % 2 ^ width k) := by
  simp only [decDot,dot,sum_range]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [ct_head _ _ _ (loc_lt k _ j _ (mem_range.mp hi))]
  exact congrArg (fun x => secret k ξ i * x) (head_at k A z (branchBit b) j i (mem_range.mp hi))

theorem row_correct (b : ZMod 2) (good : K b = scheme.pub k A ξ) :
    scheme.dec k ξ (ct k A z K l) b = l b := by
  funext j
  change bitBranch (dec (k,branchBit b,coin ξ,List.ofFn ((ctCode k).enc (ct k A z K l)),j.val)) = _
  have msg := phase k (entry k A) (secret k ξ) (errorInt k ξ)
    (selection k z (slot k (branchBit b) j.val)) ((l b j).val)
    (fun i _ => errorInt_bound k ξ i) (fun _ _ => atBit_le _ _) (ZMod.val_lt _)
  have htail : tailValue k z (K b) (l b) (branchBit b) j.val =
      (∑ i ∈ range (samples k), sampleValue k A ξ i % 2 ^ width k *
        selection k z (slot k (branchBit b) j.val) i) + (l b j).val * (2 ^ width k / 2) := by
    rw [tailValue,good,atBit_raw]
    congr 1
    exact Finset.sum_congr rfl fun i hi =>
      congrArg (fun x => x * _) (pub_at k A ξ i (mem_range.mp hi))
  simp only [dec]
  rw [inner_at,tail_at,htail]
  have hret : ∀ x : ZMod 2, bitBranch (decide (x.val = 1)) = x := by decide
  exact (congrArg bitBranch msg).trans (hret _)

theorem decrypts (b : ZMod 2) (other : Bits (keySize k)) (u d d' : Bits 0) :
    (params scheme k).dec u ((params scheme k).secret ξ)
      ((params scheme k).encrypt A u
        (fun a => if a = b then (params scheme k).pubKey A ξ else other)
        l ((params scheme k).offset d d') z) b ((params scheme k).offset d d' b) = l b := by
  exact row_correct k A ξ z (fun a => if a = b then scheme.pub k A ξ else other)
    l b (ite_eq_left rfl)

def exactCorrect : Correct scheme k where
  decFail := 0
  dec_correct := by
    intro b μ other
    have e (A : (params scheme k).Row → (params scheme k).RowPub)
        (u : (params scheme k).SharedPub) (d d' : (params scheme k).Offset)
        (kc : (params scheme k).Row → (params scheme k).KeyCoins)
        (ec : (params scheme k).Row → (params scheme k).EncCoins) :
        ¬ ∃ i, (params scheme k).dec u ((params scheme k).secret (kc i))
          ((params scheme k).encrypt (A i) u
            (fun a => if a = b i then (params scheme k).pubKey (A i) (kc i) else other i)
            (μ i) ((params scheme k).offset d d') (ec i)) (b i)
            ((params scheme k).offset d d' (b i)) ≠ μ i (b i) := by
      rintro ⟨i,h⟩
      exact h (decrypts k (A i) (kc i) (ec i) (μ i) (b i) (other i) u d d')
    simp [averagePi,e]

end Regev

end EchoOT.BatchOT.FS.Growing38
