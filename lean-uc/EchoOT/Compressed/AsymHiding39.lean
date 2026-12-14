import EchoOT.Compressed.AsymPair39
import EchoOT.Compressed.AsymLHL39
import EchoOT.Compressed.AsymRate39

/-! # Statistical row hiding for every public matrix and sibling key -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev
open Finset
open Kernel (raw coin setup)
open Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open scoped Classical BigOperators
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

variable (k : ℕ) (A : Bits (aSize k))

/-- The per-key error controls the supremum over all tests and labels.
The test may depend on both public keys. -/
theorem distance_le (K : ZMod 2 → Bits (keySize k)) (b : ZMod 2)
    (e : ℝ) (he : 0 ≤ e) (gap : single k A K b e) :
    replacementDistance scheme k A K b ≤ label k * e := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨U,l,D,f,lo,hi,rfl⟩
  · exact mul_nonneg (Nat.cast_nonneg _) he
  · change |average (Cslib.Probability.PMF.uniformOfFintype (Bits (ecSize k)))
        (fun z => f (ct k A z K l)) -
      average (Cslib.Probability.PMF.uniformOfFintype (Bits (ecSize k)))
        (fun z => 𝔼 v : Tail k, f (replace k b (ct k A z K l) v))| ≤ _
    rw [average_uniform,average_uniform]
    exact row_test k A K l b e gap f lo hi

/-- Only the target key is averaged. The sibling key and the public
matrix are fixed even when the conditional head distribution is singular. -/
theorem moment_le (b : ZMod 2) (sibling : Bits (keySize k)) :
    replacementMoment scheme k A b sibling ≤ rate k ^ 2 := by
  obtain ⟨e,he,ht,hm⟩ := LHL.leftover (V := Res k) (K := Bits (keySize k)) (X := Sel k) (observe k A) (hash k) (universal k)
  let keys (x : Bits (keySize k)) (a : ZMod 2) := if a = b then x else sibling
  have d (x : Bits (keySize k)) : replacementDistance scheme k A (keys x) b ≤ label k * e x := by
    apply distance_le k A _ _ _ (he x)
    unfold single
    rw [show keys x b = x by simp [keys]]
    exact ht x
  change (𝔼 x : Bits (keySize k), replacementDistance scheme k A (keys x) b ^ 2) ≤ _
  calc
    _ ≤ 𝔼 x, (label k : ℝ) ^ 2 * e x ^ 2 := by
      apply Finset.expect_le_expect
      intro x _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (distance_range scheme k A (keys x) b).1 (d x) _
    _ ≤ _ := by
      rw [← Finset.mul_expect,rate_sq]
      exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

theorem statistical_le : statisticalError scheme k ≤ rate k := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨rate_nonneg k, csSup_le ⟨0, Set.mem_insert _ _⟩ ?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨⟨M,b,x⟩,rfl⟩
  · exact sq_nonneg _
  · exact moment_le k M b x

theorem rowHiding : Cslib.Crypto.Negligible (fun k => (statisticalError scheme k).toNNReal) :=
  Cslib.Crypto.negligible_of_le rate_negligible
    (fun k => Real.toNNReal_mono (statistical_le k))

end EchoOT.BatchOT.FS.Growing38.Regev
