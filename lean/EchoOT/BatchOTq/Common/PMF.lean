module

public import EchoOT.BatchOTq.Common.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PMF.Event

/-!
# Laws: reordering independent draws, and uniform draws

Facts about `PMF` that several files of the port had each proved as copies. Each is stated once
here, in the namespace `EchoOT.BatchOTq`.

## Main results

* `bind_map_comm`, `bind_comm_two`: independent draws commute.
* `uniform_prod_bind`: a uniform pair is two independent uniform draws.
* `map_fun_const`: the image of a law under a constant map.
* `uniform_toOuterMeasure_toReal`: the probability of an event under a uniform draw, as the mean
  of its indicator.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open scoped BigOperators ENNReal

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- The image of a law under a constant map. -/
theorem map_fun_const {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- Two independent draws, one mapped: the order does not matter. -/
theorem bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

/-- A draw moved past two others. -/
theorem bind_comm_two {α β δ γ : Type} (p : PMF α) (q : PMF β) (r : PMF δ)
    (f : α → β → δ → PMF γ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
      q.bind fun b => r.bind fun c => p.bind fun a => f a b c := by
  rw [PMF.bind_comm p q]
  exact congrArg _ (funext fun b => PMF.bind_comm _ _ _)

/-- A uniform pair is two independent uniform draws. -/
theorem uniform_prod_bind {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α × β → PMF γ) :
    (𝒰 (α × β)).bind g = (𝒰 α).bind fun a => (𝒰 β).bind fun b => g (a, b) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_map]
  rfl

/-- The probability of an event under a uniform draw, as the mean of its indicator. -/
theorem uniform_toOuterMeasure_toReal {α : Type} [Fintype α] [Nonempty α] (E : Set α)
    [DecidablePred (· ∈ E)] :
    ((𝒰 α).toOuterMeasure E).toReal = 𝔼 a, if a ∈ E then (1 : ℝ) else 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top ((𝒰 α).apply_ne_top a)
      (Set.indicator_le_self E _ a)), Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ E <;>
    simp [Set.indicator, ha, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]

end EchoOT.BatchOTq
