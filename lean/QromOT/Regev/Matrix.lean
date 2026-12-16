import QromOT.Regev.Gaussian.Read
import QromOT.Regev.Universal
import CslibFrontier.Crypto.Computational.LWE.QuantumWord
import CslibFrontier.Crypto.Computational.ProductHybrid

/-! # Matching one growing Regev row to CSLib's decision-LWE experiment -/

noncomputable section
namespace QromOT.BatchOT.FS.Growing.Regev

open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Asym Asym.Narrow Asym.Narrow.BinaryWords Kernel
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod pi pi_apply pi_map pi_bind
  pi_uniformOfFintype uniformOfFintype_bind_map uniformOfFintype_map_equiv)
open scoped NNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

abbrev Rq (k : ℕ) := ZMod (2 ^ width k)
abbrev Aug (k : ℕ) := Matrix (Fin (samples k)) (Fin (n k + 1)) (Rq k)
abbrev RowPair (k : ℕ) := Bits (aSize k) × Bits (keySize k)

/-- Reduction of a signed coefficient into the public residue ring. -/
def drawResidue (k : ℕ) (v : Bits (GaussianSampler.tape k)) : Rq k :=
  (GaussianSampler.draw k (List.ofFn fun i => decide (v i = 1)) : Rq k)

/-- Actual law of one capped sampler, including its fallback. -/
def sampledNoise (k : ℕ) : PMF (Rq k) :=
  (uniformOfFintype (Bits (GaussianSampler.tape k))).map (drawResidue k)

theorem sampledNoise_eq (k : ℕ) :
    sampledNoise k = (ProbComp.eval (Probability.sampleZ (GaussianSampler.input k))).map
      (fun z : ℤ => (z : Rq k)) := by
  rw [← GaussianSampler.draw_law, PMF.map_comp]
  rfl

theorem matrix_size (k : ℕ) : aSize k = (samples k * n k) * width k := by
  unfold aSize keySize
  ac_rfl

def matrixPart (k : ℕ) : Bits (aSize k) ≃ Matrix (Fin (samples k)) (Fin (n k)) (Rq k) :=
  (Equiv.arrowCongr (finCongr (matrix_size k)) (Equiv.refl _)).trans
    ((blocks _ _ (positive k)).trans
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.curry _ _ _).trans Matrix.of)))

def matrixPair (k : ℕ) : RowPair k ≃ Aug k :=
  ((matrixPart k).prodCongr (blocks _ _ (positive k))).trans LWE.augmentedMatrixEquiv

theorem sizedBlock (k : ℕ) {s m : ℕ} (h : s = m * width k) (x : Bits s) (i : Fin m) :
    blocks m _ (positive k) ((Equiv.arrowCongr (finCongr h) (Equiv.refl _)) x) i =
      (atWord (raw x) (width k) i.val : Rq k) := by
  subst s
  rfl

theorem matrixPart_eq (k : ℕ) (x : Bits (aSize k)) (i : Fin (samples k)) (j : Fin (n k)) :
    matrixPart k x i j = (atWord (raw x) (width k) (i.val * n k + j.val) : Rq k) := by
  change blocks _ _ (positive k) ((Equiv.arrowCongr (finCongr (matrix_size k))
    (Equiv.refl _)) x) (finProdFinEquiv (i,j)) = _
  rw [sizedBlock]
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

theorem entry_eq (k : ℕ) (A : Bits (aSize k)) (i : Fin (samples k)) (j : Fin (n k)) :
    (entry k A i.val j.val : Rq k) = matrixPart k A i j := by
  rw [entry, matrixPart_eq, atWord_value, atWord_value, setup, extend,
    Equiv.apply_symm_apply]
  have h : ofBits (List.ofFn (pad (answers k) ((bitsCode _).enc A))) = ofBits (raw A) :=
    padWord_value (w := answers k) (x := (bitsCode _).enc A)
      ((code_width _).trans_le (by unfold answers; omega))
  rw [h]

theorem raw_append {m t : ℕ} (v : Bits m) (w : Bits t) :
    raw (Fin.append v w) = raw v ++ raw w := by
  unfold raw
  rw [code_bits, code_bits, code_bits, List.ofFn_add]
  simp [Fin.append_right]

theorem public_eq (k : ℕ) (A : Bits (aSize k)) (v : Bits (n k * width k))
    (w : Bits (samples k * GaussianSampler.tape k)) :
    matrixPair k (A, scheme.pub k A (Fin.append v w)) =
      LWE.publicMatrix (matrixPart k A) (blocks _ _ (positive k) v)
        (fun i => drawResidue k (splitTapes _ _ w i)) := by
  funext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · change (atWord (raw (scheme.pub k A _)) (width k) i.val : Rq k) =
      (∑ j, matrixPart k A i j * blocks _ _ (positive k) v j) + _
    erw [pub_at k A (Fin.append v w) _ i.isLt, sampleValue, ZMod.natCast_mod, Nat.cast_add,
      ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      erw [Nat.cast_mul, entry_eq, secret, atWord_coin, raw_append,
        atWord_append_left _ _ _ _ (by rw [raw_length, ← Nat.succ_mul]
                                       exact Nat.mul_le_mul_right _ j.isLt)]
      rfl
    · erw [errorInt, readError, slice_append v w i]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
        ZMod.intCast_mod]
      rfl
  · rfl

end QromOT.BatchOT.FS.Growing.Regev
