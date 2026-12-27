import QromOT.Grouped.EightSignMoment
import QromOT.Grouped.EightRunCover
import QromOT.Grouped.EightTailMGF

/-! # Combining the analytic and combinatorial decoder bounds -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback
open Runs

def peak (J : Finset Pos) := max 1 (univ.sup fun d => (edges J d).card)

def bucket (j : ℕ) (p : Bool) (s : ℕ) :=
  (family j p ∅).filter fun J => peak J = s

def budget (j : ℕ) (p : Bool) (k : ℕ) :=
  if k ≤ 1 then packingCap j p 0 else coverCap j p k

theorem peak_ge (J : Finset Pos) (d : Lag) : (edges J d).card ≤ peak J :=
  (le_sup (f:=fun t => (edges J t).card) (mem_univ d)).trans (le_max_right _ _)

theorem bucket_card {j s k : ℕ} (p : Bool) (hk : k ≤ s) :
    (bucket j p s).card ≤ budget j p k := by
  unfold budget
  split
  · exact (card_le_card (filter_subset _ _)).trans (family_bound p (F:=∅) (by simp))
  · rename_i h
    refine (card_le_card ?_).trans (cover_bound j p k)
    intro J hJ
    obtain ⟨hJ,hE⟩ := mem_filter.mp hJ
    have he : ∃ d : Lag, k ≤ (edges J d).card := by
      by_contra! e
      have t : univ.sup (fun d => (edges J d).card) ≤ k-1 :=
        Finset.sup_le fun i _ => Nat.le_pred_of_lt (e i)
      unfold peak at hE
      omega
    obtain ⟨d,hd⟩ := he
    exact cover_mem hJ (by omega) d hd

theorem mean_fiber (j : ℕ) (p : Bool) (h : 1 < j) :
    subsetMean j p = ∑ s ∈ Icc 1 (j-1), ∑ J ∈ bucket j p s, 𝔼 x, hit J x := by
  have hv (J) (hj : J ∈ family j p ∅) : peak J ∈ Icc 1 (j-1) := by
    have he := (family_mem.mp hj).2.1
    refine mem_Icc.mpr ⟨le_max_left _ _, max_le (by omega) (Finset.sup_le fun d _ => ?_)⟩
    exact (edge_count d).trans (by omega)
  unfold bucket
  rw [sum_fiberwise_of_maps_to hv,← expect_sum_comm,subsetMean,average_uniform]
  refine expect_congr rfl fun x _ => ?_
  unfold hit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  cases p <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · apply congrArg Nat.cast
    apply congrArg Finset.card
    ext J
    simp [bad, family_mem]
  · apply congrArg Nat.cast
    apply congrArg Finset.card
    ext J
    simp [rivals,bad,family_mem,and_assoc,and_comm,and_left_comm]

def massBound (j s : ℕ) (t : ℝ) := (2:ℝ)^j * tailFactor j t *
  exp (intercept j t) * exp (signLoss j s (gradient j t))

theorem bucket_bound {j s k : ℕ} (p : Bool) (h : 1 < j) (hs : 0 < s) (hk : k ≤ s)
    {t : ℝ} (ht : Tilt j t) :
    (∑ J ∈ bucket j p s, 𝔼 x, hit J x) ≤ budget j p k * massBound j s t := by
  have ht' := ht.pos
  have hp : 0 ≤ massBound j s t := by unfold massBound tailFactor; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bucket_card p hk)) hp)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun J hJ => ?_
  obtain ⟨hf,he⟩ := mem_filter.mp hJ
  have H := (family_mem.mp hf).2.1
  subst j
  refine (support_bound (by omega) ht).trans ?_
  exact mul_le_mul_of_nonneg_left (sign_bound h (gradient_nonneg ht) hs
    (fun d => (peak_ge J d).trans_eq he)) (by unfold tailFactor; positivity)

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
