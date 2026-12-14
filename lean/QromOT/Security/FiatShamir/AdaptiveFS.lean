/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.QueryComplexity.Quantum.MeasuredPrefix
import all CslibFrontier.Computability.QueryComplexity.Quantum.MeasuredPrefix
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Adaptive selection of a classical address of a quantum value oracle

A measured prefix outputs a classical history. An arbitrary readout chooses a table address
from it. Updating this address by an address-dependent value costs at most the prefix's
disturbance budget in the direct sum of history spaces.

The disturbance induction below generalizes the pinned CSLib measured-prefix induction to
different replacements at different addresses.
-/

public section

namespace QromOT.BatchOT.AdaptiveFS

open Cslib Cslib.Quantum Cslib.Quantum.MeasuredPrefix Finset Cslib.OracleComp
open scoped BigOperators

variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
private theorem extend_bound {B C E : Type} [Fintype B] [Fintype C] [NormedAddCommGroup E]
    (u : (ι → D) → B → E) (move : (ι → D) → (B → E) → C → E)
    (H : ι → D) (v : ι → D) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (prev : ∑ i, ∑ b, ‖u (Function.update H i (v i)) b - u H b‖ ^ 2 ≤ d ^ 2)
    (isom : ∀ G x y, (∑ c, ‖move G x c - move G y c‖ ^ 2) = ∑ b, ‖x b - y b‖ ^ 2)
    (localCost : ∑ i, ∑ c, ‖move (Function.update H i (v i)) (u H) c - move H (u H) c‖ ^ 2 ≤
      e ^ 2) :
    ∑ i, ∑ c, ‖move (Function.update H i (v i)) (u (Function.update H i (v i))) c -
      move H (u H) c‖ ^ 2 ≤ (d + e) ^ 2 := by
  let G (i : ι) := Function.update H i (v i)
  have h := sum_sq_triangle (J := ι × C) (fun (i, c) => move (G i) (u (G i)) c)
    (fun (i, c) => move (G i) (u H) c) (fun (_, c) => move H (u H) c) hd he
  simp only [Fintype.sum_prod_type, isom] at h
  exact h prev localCost

private theorem sum_sq_service_change {R E : Type} [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E]
    (H : ι → D) (v : ι → D) (run : OracleComp (fun _ : ι => D) R) {K : ℕ}
    (budget : run.IsQueryBounded K) (u : E) :
    ∑ i, ∑ r, ‖(if evalPure (Function.update H i (v i)) run = r then u else 0) -
      (if evalPure H run = r then u else 0)‖ ^ 2 ≤ (2 * K : ℝ) * ‖u‖ ^ 2 := by
  classical
  let reads := (queriesWith H run).toFinset
  have stab (i : ι) (hi : i ∉ reads) :
      evalPure (Function.update H i (v i)) run = evalPure H run :=
    (interpret_id_congr H (Function.update H i (v i)) run fun _ hj =>
      Function.update_of_ne (fun he => hi (by simpa [he, reads] using hj)) ..).1
  have row (i : ι) :
      (∑ r, ‖(if evalPure (Function.update H i (v i)) run = r then u else 0) -
        (if evalPure H run = r then u else 0)‖ ^ 2) ≤
        if i ∈ reads then 2 * ‖u‖ ^ 2 else 0 := by
    by_cases hi : i ∈ reads
    · rw [ite_eq_left hi]
      rcases eq_or_ne (evalPure (Function.update H i (v i)) run) (evalPure H run) with hab | hab
      · simp [hab]
      · rw [Fintype.sum_eq_add _ _ hab fun r ⟨ha, hb⟩ => by simp [ha.symm, hb.symm]]
        simp [hab, hab.symm, two_mul]
    · simp [hi, stab i hi]
  calc
    _ ≤ ∑ i, if i ∈ reads then 2 * ‖u‖ ^ 2 else 0 := sum_le_sum fun i _ => row i
    _ = reads.card * (2 * ‖u‖ ^ 2) := by simp
    _ ≤ K * (2 * ‖u‖ ^ 2) := by
      gcongr
      exact_mod_cast (List.toFinset_card_le _).trans (budget.length_queriesWith_le H)
    _ = _ := by ring

/-- Sum, over changed table addresses and all outward histories, of the squared difference
between the two retained states. The estimate includes all earlier adaptive classical services
and coherent calls on this same table. -/
theorem sum_sq_state_updateAt_sub_le {B} [Fintype B] (p : MeasuredPrefix ι D V W B)
    (ψ : ValueState ι V W) (hψ : ‖ψ‖ = 1) (H : ι → D) (v : ι → D) :
    ∑ i, ∑ b, ‖p.state step ψ (Function.update H i (v i)) b - p.state step ψ H b‖ ^ 2 ≤
      p.updateCost ^ 2 := by
  induction p with
  | start => simp [state, updateCost]
  | localGate p g ih => simpa only [state, updateCost, ← map_sub, LinearIsometry.norm_map] using ih
  | @coherent B _ p enabled gate ih =>
    let move (G : ι → D) (x : B → ValueState ι V W) (b : B) :=
      gate b (if enabled b then valueOracle step G (x b) else x b)
    apply extend_bound (p.state step ψ) move H v p.updateCost_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ih
    · intro G x y
      exact sum_congr rfl fun b _ => by cases hv : enabled b <;> simp [move, hv, ← map_sub]
    · rw [sum_comm]
      calc
        _ ≤ ∑ b, 4 * ‖p.state step ψ H b‖ ^ 2 := by
          refine sum_le_sum fun b _ => ?_
          cases hv : enabled b with
          | false => simp [move, hv]
          | true =>
            simp only [move, hv, ↓reduceIte, ← map_sub (gate b), LinearIsometry.norm_map]
            calc
              _ ≤ ∑ i, (2 * ‖querySlice i (p.state step ψ H b)‖) ^ 2 := by
                exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
                  (norm_valueOracle_update_sub_le ..) 2
              _ = _ := by norm_num [mul_pow, ← mul_sum, sum_sq_norm_querySlice]
        _ = _ := by rw [← mul_sum, sum_sq_state, hψ]; norm_num
  | @measure B M _ _ _ p read ih =>
    simpa only [state, updateCost, Fintype.sum_prod_type, ← map_sub,
      sum_sq_norm_projOutcomes_fibers] using ih
  | @service B R _ _ _ p run K budget ih =>
    let move (G : ι → D) (x : B → ValueState ι V W) (br : B × R) :=
      if evalPure G (run br.1) = br.2 then x br.1 else 0
    apply extend_bound (p.state step ψ) move H v p.updateCost_nonneg
      (Real.sqrt_nonneg (2 * (K : ℝ))) ih
    · exact fun G x y => by simp only [move, Fintype.sum_prod_type, sum_sq_record]
    · simp only [move, Fintype.sum_prod_type]
      rw [sum_comm]
      calc
        _ ≤ ∑ b, (2 * K : ℝ) * ‖p.state step ψ H b‖ ^ 2 := sum_le_sum fun b _ =>
          sum_sq_service_change H v (run b) (budget b) _
        _ = _ := by rw [← mul_sum, sum_sq_state, Real.sq_sqrt (by positivity), hψ, one_pow, mul_one]

/-- Take the updated history amplitude only at the address actually selected by that
history. This remains valid when several histories select the same address. -/
theorem adaptive_diagonal {B} [Fintype B] (p : MeasuredPrefix ι D V W B)
    (ψ : ValueState ι V W) (hψ : ‖ψ‖ = 1) (H : ι → D) (v : ι → D) (read : B → ι) :
    ∑ b, ‖p.state step ψ (Function.update H (read b) (v (read b))) b‖ ^ 2 ≤
      (p.updateCost + 1) ^ 2 := by
  let A (i : ι) (b : B) := p.state step ψ (Function.update H i (v i)) b
  let U := p.state step ψ H
  have diag : ∑ b, ‖A (read b) b - U b‖ ^ 2 ≤ p.updateCost ^ 2 := calc
    _ ≤ ∑ b, ∑ i, ‖A i b - U b‖ ^ 2 := sum_le_sum fun b _ =>
      single_le_sum (fun i _ => sq_nonneg ‖A i b - U b‖) (mem_univ (read b))
    _ ≤ _ := by rw [sum_comm]; exact sum_sq_state_updateAt_sub_le step p ψ hψ H v
  have base : ∑ b, ‖U b‖ ^ 2 ≤ (1 : ℝ) ^ 2 := (p.sum_sq_state step ψ H).le.trans (by rw [hψ])
  simpa only [sub_zero] using sum_sq_triangle (fun b => A (read b) b) U (fun _ => 0)
    p.updateCost_nonneg zero_le_one diag (by simpa only [sub_zero] using base)


private theorem productMean {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 xy : X × Y, f xy) = 𝔼 x : X, 𝔼 y : Y, f (x,y) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset X) (univ : Finset Y) f

/-- The classical averaging step. A uniform table evaluated at the selected address may
be biased. Swapping that entry with an independent value charges the maximum density
of a marked row and the diagonal mass of the perturbed computation. -/
theorem adaptive_mean {B : Type} [Fintype B] [Fintype D] [Nonempty D]
    (read : B → ι) (w : (ι → D) → B → ℝ) (hw : ∀ H b, 0 ≤ w H b)
    (mark : ι → D → Bool) (δ C : ℝ)
    (density : ∀ i, (𝔼 v : D, if mark i v then (1 : ℝ) else 0) ≤ δ)
    (hδ : 0 ≤ δ)
    (diagonal : ∀ (H v : ι → D), ∑ b, w (Function.update H (read b) (v (read b))) b ≤ C) :
    (𝔼 H : ι → D, ∑ b, if mark (read b) (H (read b)) then w H b else 0) ≤ δ * C := by
  classical
  let row (G : ι → D) (i : ι) := ∑ b ∈ univ.filter (fun b => read b = i), w G b
  have partition (f : B → ℝ) :
      (∑ i, ∑ b ∈ univ.filter (fun b => read b = i), f b) = ∑ b, f b := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  have start (G : ι → D) :
      (∑ b, if mark (read b) (G (read b)) then w G b else 0) =
      ∑ i, if mark i (G i) then row G i else 0 := by
    rw [← partition (fun b => if mark (read b) (G (read b)) then w G b else 0)]
    apply sum_congr rfl
    intro i _
    by_cases hi : mark i (G i) = true
    · simp only [hi, ↓reduceIte, row]
      exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]; simp [hi]
    · simp only [hi]
      exact sum_eq_zero fun b hb => by rw [(mem_filter.mp hb).2]; simp [hi]
  let F (hv : (ι → D) × D) (i : ι) :=
    if mark i hv.2 then row (Function.update hv.1 i hv.2) i else 0
  have swap (i : ι) :
      (𝔼 hv : (ι → D) × D, if mark i (hv.1 i) then row hv.1 i else 0) =
      𝔼 hv : (ι → D) × D, F hv i := by
    let g (hv : (ι → D) × D) := (Function.update hv.1 i hv.2, hv.1 i)
    have hg : Function.Involutive g := by rintro ⟨a,v⟩; simp [g]
    exact Fintype.expect_equiv hg.toPerm _ _ fun hv => by simp [F, g, Function.Involutive.toPerm]
  have bound (H : ι → D) : (𝔼 v : D, ∑ i, F (H,v) i) ≤ δ * C := by
    have best (i : ι) := exists_max_image (univ : Finset D)
      (fun v => row (Function.update H i v) i) univ_nonempty
    choose v _ hv using best
    let top (i : ι) := row (Function.update H i (v i)) i
    have htop (i) : 0 ≤ top i := sum_nonneg fun b _ => hw _ b
    have each (i) : (𝔼 t : D, F (H,t) i) ≤ δ * top i := calc
      _ ≤ 𝔼 t : D, (if mark i t then (1 : ℝ) else 0) * top i := by
        apply expect_le_expect
        intro t _
        cases h : mark i t <;> simp [F, h, top, hv i t (mem_univ t)]
      _ = _ * top i := (expect_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (density i) (htop i)
    have total : ∑ i, top i ≤ C := by
      convert diagonal H v using 1
      rw [← partition (fun b => w (Function.update H (read b) (v (read b))) b)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
    rw [expect_sum_comm]
    exact (sum_le_sum fun i _ => each i).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left total hδ)
  calc
    _ = 𝔼 hv : (ι → D) × D, ∑ i, if mark i (hv.1 i) then row hv.1 i else 0 := by
      rw [productMean]; simp_rw [Fintype.expect_const, start]
    _ = 𝔼 hv : (ι → D) × D, ∑ i, F hv i := by simp_rw [expect_sum_comm, swap]
    _ ≤ _ := by
      rw [productMean, ← Fintype.expect_const (ι := ι → D) (δ * C)]
      exact expect_le_expect fun H _ => bound H

/-- A measured quantum prefix that outputs an address whose oracle value is marked.
For Q coherent queries and no classical oracle services the multiplier is (2Q+1)². -/
theorem sparse_search {B : Type} [Fintype B] [Fintype D] [Nonempty D]
    (p : MeasuredPrefix ι D V W B) (ψ : ValueState ι V W) (hψ : ‖ψ‖ = 1)
    (read : B → ι) (mark : ι → D → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (density : ∀ i, (𝔼 v : D, if mark i v then (1 : ℝ) else 0) ≤ δ) :
    (𝔼 H : ι → D, ∑ b, if mark (read b) (H (read b)) then ‖p.state step ψ H b‖ ^ 2 else 0) ≤
      δ * (p.updateCost + 1) ^ 2 :=
  adaptive_mean read _ (fun _ _ => sq_nonneg _) mark _ _ density hδ
    (fun H v => adaptive_diagonal step p ψ hψ H v read)

end QromOT.BatchOT.AdaptiveFS
