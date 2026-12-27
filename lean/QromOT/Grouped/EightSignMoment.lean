import QromOT.Grouped.EightEdgeWalk
import QromOT.Grouped.EightIncidence

/-! # Averaging over the directions of all signed tests -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback

theorem half_turn (s : Axis → ℝ) : corr s 256 = 0 := by
  have H := corr_reverse s 256
  rw [show -(256:Axis) = 256 by decide,
    show wrap 256 256 = -1 from ite_eq_right (by decide)] at H
  linarith

theorem square_lags (s : Axis → ℝ) :
    squareSum s = 2 * ∑ d : Lag, corr s d.val ^ 2 := by
  let f := fun d => (off s d)^2
  let g := fun d : Axis => if 0 < d.val ∧ d.val < 256 then corr s d ^ 2 else 0
  have rev (d : Axis) : corr s (-d)^2 = corr s d^2 := by
    rw [corr_reverse,mul_pow,pow_two (wrap _ _),wrap_sq,one_mul]
  have E (d : Axis) : f d = g d + g (-d) := by
    unfold g f off
    rw [rev]
    by_cases z : d = 0
    · simp [z]
    by_cases eq : d = 256
    · subst d
      rw [half_turn]
      split_ifs <;> norm_num
    have ht : d.val ≠ 256 := fun h => eq (Fin.ext h)
    have hn : d.val ≠ 0 := fun h => z (Fin.ext h)
    rw [Fin.val_neg,ite_eq_right z]
    split_ifs <;> first | omega | ring
  change ∑ d, f d = _
  rw [sum_congr rfl (fun d _ => E d),sum_add_distrib,
    show ∑ d, g (-d) = ∑ d, g d from Equiv.sum_comp (Equiv.neg Axis) g,← two_mul]
  unfold g
  rw [← sum_filter]
  exact congrArg ((2:ℝ) * ·) (sum_subtype _ (fun _ => by simp) (fun d => corr s d ^ 2))

variable {J : Finset Pos}

theorem sign_product (h : 1 < J.card) (c : ℝ) :
    (𝔼 b : J → Bool, exp (c*squareSum (signs b))) ^ (J.card-1) ≤
      ∏ d : Lag, walk (↑(J.card-1 : ℕ)*(2*c)) (edges J d).card 0 := by
  let f := fun d : Lag => fun b : J → Bool => exp (2*c*(corr (signs b) d.val)^2)
  have hl : LocalFactors incident univ f := by
    intro d x y H
    unfold f
    rw [edge_sum,edge_sum]
    have e : ∑ p ∈ edges J d, summand d x p = ∑ p ∈ edges J d, summand d y p := by
      refine sum_congr rfl fun ⟨i,k⟩ he => ?_
      obtain ⟨hi,hk⟩ := incident_on he
      simp only [summand,H i (mem_univ i) hi,H k (mem_univ k) hk]
    rw [e]
  have H := finner (D:=J.card-1) (by omega) incident incident_card f (fun _ _ => exp_pos _) hl
  have A (b : J → Bool) : ∏ d, f d b = exp (c*squareSum (signs b)) := by
    unfold f
    rw [← exp_sum,← mul_sum,square_lags,mul_assoc,mul_left_comm]
  have B (d : Lag) : (𝔼 b, (f d b)^(J.card-1)) =
      walk (↑(J.card-1 : ℕ)*(2*c)) (edges J d).card 0 := by
    rw [← corr_walk]
    refine expect_congr rfl fun b _ => ?_
    unfold f
    rw [← exp_natCast_mul,← mul_assoc]
  simpa only [A,B] using H

def signLoss (j s : ℕ) (c : ℝ) :=
  (j:ℝ) * log (walk (↑(j-1 : ℕ)*(2*c)) s 0) / (2*s)

theorem sign_bound (h : 1 < J.card) {c : ℝ} (hc : 0 ≤ c)
    {s : ℕ} (hs : 0 < s) (hm : ∀ d, (edges J d).card ≤ s) :
    (𝔼 b : J → Bool, exp (c*squareSum (signs b))) ≤ exp (signLoss J.card s c) := by
  let D := J.card-1
  let a := (D:ℝ) * (2*c)
  have ha : 0 ≤ a := by unfold a; positivity
  let M := fun n => log (walk a n 0)
  have hM : 0 ≤ M s := Real.log_nonneg (walk_ge ha _ _)
  let E := 𝔼 b : J → Bool, exp (c*squareSum (signs b))
  have he : 0 < E := expect_pos (fun _ _ => exp_pos _) univ_nonempty
  have H := Real.log_le_log (pow_pos he D) (sign_product h c)
  rw [log_pow,log_prod (fun _ _ => (walk_pos ..).ne')] at H
  change (D:ℝ)*log E ≤ ∑ d, M (edges J d).card at H
  have T : (s:ℝ)*(∑ d, M (edges J d).card) ≤
      (↑(∑ d, (edges J d).card) : ℝ)*M s := by
    rw [Nat.cast_sum,mul_sum,sum_mul]
    exact sum_le_sum fun d _ => walk_chord ha (hm d)
  have k : (2:ℝ) * ↑(∑ d, (edges J d).card) ≤ (J.card:ℝ) * D := by
    exact_mod_cast edges_total J
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by unfold D; omega)
  rw [← Real.log_le_log_iff he (exp_pos _),log_exp]
  change log E ≤ (J.card:ℝ)*M s/(2*s)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg s),T,
    mul_le_mul_of_nonneg_right k hM]

theorem gradient_nonneg {j t : ℝ} (p : Tilt j t) : 0 ≤ gradient j t := by
  have g (x : ℝ) (h : x < 1) : 0 ≤ remLog x := by
    unfold remLog
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 1-x)]
  have H := g _ p.head.small
  have T := g _ p.tape.small
  unfold gradient slope
  positivity

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
