module

public import QromOT.Grouped.EightSampler
public import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Probability.StatisticalDistance.Product

/-! # Bounded fair randomness for the one-head sampler

Draw a fixed word per group and reduce it modulo the cardinality of the
coin space. Any enumeration of the coin space by the residues gives
the same bound. Running time for the enumeration is a separate obligation.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Cslib.Probability.PMF MarginalCoupling
open scoped Classical
set_option exponentiation.threshold 35000
set_option maxHeartbeats 600000

theorem coins_uniform : coins = uniformOfFintype Coins := by
  unfold coins reveal tapes
  rw [pi_uniformOfFintype,uniformOfFintype_prod]

private theorem dimensions (a b c : ℕ) :
    Fintype.card ((Fin a → Fin 103 × Fin 103) ×
      ((Fin b → Fin 154) × (Fin b → Fin 154)) × (Digit → Fin c → Fin 4)) =
      (103*103)^a * (154^b * 154^b * (4^c)^8) := by
  simp [Digit]

theorem coin_bits : Fintype.card Coins ≤ 2^32911 := by
  refine (dimensions 1536 512 308).le.trans ?_
  decide +kernel

variable {B : Type} [Fintype B] [Nonempty B]

/-- The input is a uniform bit string read as a natural number. -/
def fromBits (e : ZMod (Fintype.card B) ≃ B) (n : ℕ) (x : Fin (2^n)) : B :=
  e (x.val : ZMod (Fintype.card B))

theorem per_draw (e : ZMod (Fintype.card B) ≃ B) (b d : ℕ)
    (h : Fintype.card B ≤ 2^b) :
    dist ((uniformOfFintype (Fin (2^(b+d)))).map (fromBits e (b+d)))
      (uniformOfFintype B) ≤ (2:ℝ)⁻¹ ^ d := by
  have hd := (dist_map_le _ _ e).trans
    (dist_map_natCast_uniformOfFintype_le_div (2^(b+d)) (Fintype.card B))
  rw [uniformOfFintype_map_equiv,PMF.map_comp] at hd
  refine hd.trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,inv_pow,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

def bounded (e : ZMod (Fintype.card Coins) ≃ Coins) :=
  (uniformOfFintype (Fin (2^33200))).map (fromBits e 33200)

theorem batch {G : Type} [Fintype G] (hg : Fintype.card G ≤ 108)
    (e : ZMod (Fintype.card Coins) ≃ Coins) :
    dist (pi (α := fun _ : G => Coins) (fun _ => bounded e))
      (pi (α := fun _ : G => Coins) (fun _ => coins)) ≤ (2:ℝ)⁻¹ ^ 282 := by
  refine (dist_pi_le_sum (α := fun _ : G => Coins) _ _).trans ?_
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,coins_uniform]
  have hi : (Fintype.card G:ℝ) ≤ 108 := by exact_mod_cast hg
  refine (mul_le_mul hi (per_draw e 32911 289 coin_bits) dist_nonneg (by norm_num)).trans ?_
  norm_num

end QromOT.BatchOT.Grouped.Eight.Ring
