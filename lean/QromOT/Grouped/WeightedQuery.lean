module

public import QromOT.Grouped.PadRun
public import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Coherent queries with correlated hidden addresses

The hidden vector can have an arbitrary finite distribution. To use the
unweighted query comparison, repeat each vector a whole number of times,
rounding its mass down. The maximum mass of a single address bounds the
overlap of the repeated query slices. Taking arbitrarily fine repetitions
is a proof step and has no cost in the simulator.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.WeightedQuery
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability.PMF
open PadSwap Finset
open scoped BigOperators Classical

variable {H : Type} [Fintype H]

/-- Transfer an unweighted sum bound on arbitrary repetitions to real weights. -/
theorem weighted_sum (p f : H → ℝ) (hp : ∀ h, 0 ≤ p h) (hf : ∀ h, 0 ≤ f h) (c : ℝ)
    (bound : ∀ (n : ℕ) (m : H → ℕ), (∀ h, (m h : ℝ) ≤ n * p h) →
      ∑ h, (m h : ℝ) * f h ≤ n * c) :
    ∑ h, p h * f h ≤ c := by
  by_contra! h
  let gap := (∑ i, p i * f i) - c
  have pos : 0 < gap := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i, f i) / gap)
  have large := (div_lt_iff₀ pos).mp hn
  let m (i : H) := ⌊(n : ℝ) * p i⌋₊
  have cost := bound n m (fun i => Nat.floor_le (mul_nonneg (by positivity) (hp i)))
  have small : (n : ℝ) * (∑ i, p i * f i) ≤ (n : ℝ) * c + ∑ i, f i := by
    refine le_trans ?_ (add_le_add cost (le_refl (∑ i, f i)))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hf i)
  dsimp only [gap] at large
  rw [mul_sub] at large
  linarith only [large, small]

variable {a b : ℕ} {J L Y W R : Type}

private theorem overlap (D : H → Set (Word a)) (c : ℝ)
    (occ : ∀ u, (∑ h, if u ∈ D h then (1:ℝ) else 0) ≤ c)
    (v : EuclideanSpace ℂ (Word (a+b))) :
    ∑ h, ‖inSlice (b := b) (D h) v‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
  simp only [norm_inSlice_sq]
  rw [sum_comm, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h := mul_le_mul_of_nonneg_right (occ (BitString.fstBits (b := b) z))
    (sq_nonneg ‖v.ofLp z‖)
  simpa only [sum_mul, ite_mul, one_mul, zero_mul] using h

theorem xor_overlap (f : Query a b) (g : H → Query a b)
    (D : H → Set (Word a)) {c : ℝ} (hc : 0 ≤ c)
    (occ : ∀ u, (∑ h, if u ∈ D h then (1:ℝ) else 0) ≤ c)
    (eq : ∀ h, ∀ u ∉ D h, g h u = f u) :
    SumSqBound (fun h => (xorGate (g h) : Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate f : Matrix (Word (a+b)) (Word (a+b)) ℂ)) (2 * √c) := by
  intro v
  calc
    _ ≤ ∑ h, (2 * ‖inSlice (b := b) (D h) v‖) ^ 2 := sum_le_sum fun h _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_xorGate_sub_apply_le (eq h) v) 2
    _ = 2 ^ 2 * ∑ h, ‖inSlice (b := b) (D h) v‖ ^ 2 := by
      simp only [mul_pow, mul_sum]
    _ ≤ _ := by
      rw [mul_pow, Real.sq_sqrt hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (overlap D c occ v) (by positivity)

variable [Wires W] [Fintype R] [DecidableEq R]
  (decode : Word a → Option (J × L)) (enc : J → L → Y → Word b)
  (ρ : Init W R) (Z : Prog a b W Bool)

private theorem many (T : J → L → Y) (T' : H → J → L → Y)
    (D : H → Set (Word a)) {c : ℝ} (hc : 0 ≤ c)
    (occ : ∀ u, (∑ h, if u ∈ D h then (1:ℝ) else 0) ≤ c)
    (eq : ∀ h rest, ∀ u ∉ D h, answer decode enc (T' h) rest u = answer decode enc T rest u)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) Z Q) :
    ∑ h, ((run decode enc ρ (T' h) Z true).toReal -
      (run decode enc ρ T Z true).toReal)^2 ≤ (Q * (2 * √c)) ^ 2 := by
  let rel := fun (s t : H → J → L → Y) => s = T' ∧ t = fun _ => T
  have coupled' : (machine decode enc T).HandlerCoupled (2 * √c) rel (fun _ => 1) := by
    intro rest A B hab
    obtain ⟨ha, hb⟩ := hab
    subst A B
    exact .query (q := 0) Function.Embedding.inr _ _ _ _
      (xor_overlap (answer decode enc T rest) (fun h => answer decode enc (T' h) rest)
        D hc occ (fun h => eq h rest))
      (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,rfl,rfl⟩))
  have h := QMachine.gatesDifferUntil_runFrom R coupled' Z hq
    (sA := T') (sB := fun _ => T) ⟨rfl,rfl⟩
  have hd := h.sum_sq_le {true} ρ
  simp only [PMF.toOuterMeasure_apply_singleton] at hd
  exact hd

/-- A patch indexed by an arbitrary hidden draw costs only the square
root of the largest per-address probability, regardless of correlations. -/
theorem mean_square (p : PMF H) (T : J → L → Y) (T' : H → J → L → Y)
    (D : H → Set (Word a)) {c : ℝ} (hc : 0 ≤ c)
    (occ : ∀ u, (∑ h, if u ∈ D h then (p h).toReal else 0) ≤ c)
    (eq : ∀ h rest, ∀ u ∉ D h, answer decode enc (T' h) rest u = answer decode enc T rest u)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) Z Q) :
    ∑ h, (p h).toReal * ((run decode enc ρ (T' h) Z true).toReal -
      (run decode enc ρ T Z true).toReal)^2 ≤ (Q * (2 * √c)) ^ 2 := by
  refine weighted_sum _ _ (fun _ => ENNReal.toReal_nonneg) (fun _ => sq_nonneg _) _
    (fun n m hm => ?_)
  let U := Σ h, Fin (m h)
  have ho (u : Word a) : (∑ r : U, if u ∈ D r.1 then (1:ℝ) else 0) ≤ n * c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (occ u) (Nat.cast_nonneg n))
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_le_sum fun h _ => ?_
    by_cases hu : u ∈ D h
    · simpa [hu] using hm h
    · simp [hu]
  have h := many decode enc ρ Z T (fun r : U => T' r.1) (fun r => D r.1)
    (mul_nonneg (Nat.cast_nonneg n) hc) ho (fun r => eq r.1) hq
  rw [Fintype.sum_sigma] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring


theorem mean (p : PMF H) (T : J → L → Y) (T' : H → J → L → Y)
    (D : H → Set (Word a)) {c : ℝ} (hc : 0 ≤ c)
    (occ : ∀ u, (∑ h, if u ∈ D h then (p h).toReal else 0) ≤ c)
    (eq : ∀ h rest, ∀ u ∉ D h, answer decode enc (T' h) rest u = answer decode enc T rest u)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) Z Q) :
    |(∑ h, (p h).toReal * (run decode enc ρ (T' h) Z true).toReal) -
      (run decode enc ρ T Z true).toReal| ≤ Q * (2 * √c) := by
  let d := fun h => (run decode enc ρ (T' h) Z true).toReal - (run decode enc ρ T Z true).toReal
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => (p i).toReal * d i) (f := fun i => (p i).toReal)
    (g := fun i => (p i).toReal * d i ^ 2)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (fun _ _ => by ring_nf; rfl)
  rw [sum_toReal, one_mul] at h
  have hs := h.trans (mean_square decode enc ρ Z p T T' D hc occ eq hq)
  have hab := (sq_le_sq.mp hs).trans_eq (abs_of_nonneg (by positivity))
  simpa only [d, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul] using hab

end QromOT.BatchOT.Grouped.WeightedQuery
