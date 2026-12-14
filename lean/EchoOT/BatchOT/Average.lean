module

public import CslibFrontier.Probability.PMF.Map
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite averages over private coins

`average draw f` is the expectation of `f` under a finite probability mass function. The
definition and the lemmas `average_const`, `average_mono`, `average_gap_le` are copied from
`EchoOT.ProofInterface`, and `average_sum`, `average_comm`, `average_uniform`, `average_bind`,
`average_map` from `EchoOT.AdaptiveProof`, so that the batch files need not import the
single-OT proof interface.

`averagePi law f` averages over a vector of independent draws from `law`, one per index.
-/

@[expose] public section

namespace EchoOT.BatchOT

open Finset
open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- A finite expectation over private random tapes. -/
noncomputable def average {X : Type} [Fintype X] (draw : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x, (draw x).toReal * f x

/-- Independent draws from `law` at every index `i : ι`. -/
noncomputable def averagePi {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    (law : PMF X) (f : (ι → X) → ℝ) : ℝ :=
  ∑ x : ι → X, (∏ i, (law (x i)).toReal) * f x

theorem average_const {X : Type} [Fintype X] (draw : PMF X) (a : ℝ) :
    average draw (fun _ => a) = a := by
  have total : (∑ x, draw x) = 1 := by simpa only [tsum_fintype] using draw.tsum_coe
  have realTotal : ∑ x, (draw x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => draw.apply_ne_top x), total, ENNReal.toReal_one]
  rw [average, ← sum_mul, realTotal, one_mul]

theorem average_mono {X : Type} [Fintype X] (draw : PMF X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : average draw f ≤ average draw g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem average_gap_le {X : Type} [Fintype X] (draw : PMF X) {f g : X → ℝ} {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ ε) : |average draw f - average draw g| ≤ ε := by
  calc
    _ = |∑ x, (draw x).toReal * (f x - g x)| := by
      simp only [average, mul_sub, sum_sub_distrib]
    _ ≤ ∑ x, (draw x).toReal * |f x - g x| := by
      simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        abs_sum_le_sum_abs (fun x => (draw x).toReal * (f x - g x)) univ
    _ ≤ _ := by
      rw [← average_const draw ε]
      exact average_mono draw h

theorem average_sum {X Y : Type} [Fintype X] [Fintype Y]
    (draw : PMF X) (f : X → Y → ℝ) :
    average draw (fun i => ∑ j, f i j) = ∑ j, average draw (fun i => f i j) := by
  simp only [average, mul_sum]
  exact sum_comm

theorem average_comm {X Y : Type} [Fintype X] [Fintype Y]
    (x : PMF X) (y : PMF Y) (f : X → Y → ℝ) :
    average x (fun i => average y (f i)) = average y (fun j => average x (fun i => f i j)) := by
  simp only [average, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem average_uniform {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    average (uniformOfFintype X) f = 𝔼 x, f x := by
  simp only [average, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

theorem average_bind {X Y : Type} [Fintype X] [Fintype Y] (draw : PMF X)
    (next : X → PMF Y) (f : Y → ℝ) :
    average (draw.bind next) f = average draw (fun x => average (next x) f) := by
  simp only [average, Cslib.Probability.PMF.bind_apply_toReal, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_assoc _ _ _

theorem average_map {X Y : Type} [Fintype X] [Fintype Y] (draw : PMF X)
    (map : X → Y) (f : Y → ℝ) :
    average (draw.map map) f = average draw (fun x => f (map x)) := by
  classical
  simp only [average, Cslib.Probability.PMF.map_apply_toReal, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end EchoOT.BatchOT
