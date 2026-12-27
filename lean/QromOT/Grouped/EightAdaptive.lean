module

public import QromOT.Grouped.EightSampler

/-! # Choosing the retained branch after seeing the key

A fixed target is discarded. For each possible retained branch the analysis
may use its own permutation of the seven remaining indices. The maximizing
choice is allowed to depend on the target key and offset.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Cslib.Probability.PMF Finset
open scoped Classical
set_option exponentiation.threshold 500
set_option maxHeartbeats 500000

variable {G D : Type} (orders : Other → G → Digit ≃ Option Other)
    (positions : Other → Other) (parity : Seed → Parity)
    (A : Matrix) (offset : R × R) (keys : Keys) (i : G) (t : Kept D G) (a : Digit)

def cost (u : Other) (k : Key) :=
  GroupLaw.error (coins.map (sample (orders u) parity
    (normal A offset (Function.update keys a k)) t i)) (positions u)

theorem adaptive (good : ¬ Exceptional A)
    (target : ∀ u, (orders u i).symm (some (positions u)) = a) (pick : Key → Other) :
    average (uniformOfFintype Key) (fun k =>
      cost orders positions parity A offset keys i t a (pick k) k ^ 2) ≤
        7 * (2:ℝ)⁻¹ ^ 431 := by
  let f := cost orders positions parity A offset keys i t a
  have h (u : Other) : average (uniformOfFintype Key) (fun k => f u k ^ 2) ≤
      (2:ℝ)⁻¹ ^ 431 := by
    have e := one_head (orders u) parity A offset keys i (positions u) t good
    dsimp only at e
    rw [target u] at e
    exact e
  refine le_trans (b := average (uniformOfFintype Key) (fun k => ∑ u, f u k ^ 2)) ?_ ?_
  · refine average_mono _ (fun k => ?_)
    exact single_le_sum (f := fun u => f u k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (pick k))
  rw [average_sum]
  refine (sum_le_sum (fun u _ => h u)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end QromOT.BatchOT.Grouped.Eight.Ring
