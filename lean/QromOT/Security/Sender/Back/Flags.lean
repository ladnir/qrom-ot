import QromOT.Security.Sender.Back.Core
import QromOT.Algebra.Sender.Proofs.BadWeightProbs

/-!
# The bounds at the two raise points of step 6

In the form that G1 (`RaisesOnce`, worker (e)) takes, `μ c {x | B c x} ≤ δ`:

* `flag1_prob`: at `front3` with the lazy slot, the slice `v` is drawn (`drawSlice .lazy`) after the
  extraction `e` is given; `ZeroAt ∨ SepAt` at the refreshed table `refreshT ρ T v` and `e` has
  probability at most `pz + ps` (`zeroAt_prob`, `sepAt_prob`). The event reads only the table after
  the refresh by `v`, the seed `ρ`, the key coins and `e`: nothing drawn after `v`.
* `flag2_prob`: at the decision with lazy coins, `(b, ab)` is drawn (`drawOpt none` twice) after
  the opening `f4` and the read value; `RankAt` has probability at most `pr` (`rankAt_prob`).
-/

namespace QromOT.BatchOTq.Sender.Back

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
open QromOT.BatchOT.CorruptSender.Proofs
open Cslib Cslib.Probability
open scoped BigOperators ENNReal

variable {P : Params}

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### Probabilities of events as averages -/

theorem le_ofReal_of_toReal_le {α : Type} (p : PMF α) (s : Set α) {r : ℝ}
    (h : (p.toOuterMeasure s).toReal ≤ r) : p.toOuterMeasure s ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top p s)]
  exact ENNReal.ofReal_le_ofReal h

/-- The probability of an event after a uniform draw, as the mean of the conditional
probabilities. -/
theorem unif_bind_toReal {α β : Type} [Fintype α] [Nonempty α] (g : α → PMF β) (S : Set β) :
    (((𝒰 α).bind g).toOuterMeasure S).toReal = 𝔼 a, ((g a).toOuterMeasure S).toReal := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top ((𝒰 α).apply_ne_top a)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ S)), Fintype.expect_eq_sum_div_card,
          Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div]

/-! ### The two raise points -/

open Classical in
/-- **The bound at `front3`** (G1's form): over the slice drawn at flight 3, after the extraction
`e`, the event `ZeroAt ∨ SepAt` at the refreshed table has probability at most `pz + ps`, for
every table, seed, key coins and extracted packet. -/
theorem flag1_prob [Nonempty P.Table] {pz ps : ℝ} (hz : ZeroBound P pz) (hs : SepBound P ps)
    (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (e : Option P.Packet) :
    (drawSlice (P := P) .lazy).eval.toOuterMeasure
        {v | ZeroAt (refreshT ρ T v) ρ k e ∨ SepAt (refreshT ρ T v) ρ k e} ≤
      ENNReal.ofReal (pz + ps) := by
  have hdraw : (drawSlice (P := P) .lazy).eval = (𝒰 P.Table).map some := by
    simp only [drawSlice, ProbComp.eval_map, ProbComp.eval_uniform]
  rw [hdraw, PMF.toOuterMeasure_map_apply]
  calc (𝒰 P.Table).toOuterMeasure
        (some ⁻¹' {v | ZeroAt (refreshT ρ T v) ρ k e ∨ SepAt (refreshT ρ T v) ρ k e})
      ≤ (𝒰 P.Table).toOuterMeasure ({v | ZeroAt ((P.seedSlice ρ).piecewise v T) ρ k e} ∪
          {v | SepAt ((P.seedSlice ρ).piecewise v T) ρ k e}) :=
        MeasureTheory.measure_mono fun v hv => hv
    _ ≤ (𝒰 P.Table).toOuterMeasure {v | ZeroAt ((P.seedSlice ρ).piecewise v T) ρ k e} +
          (𝒰 P.Table).toOuterMeasure {v | SepAt ((P.seedSlice ρ).piecewise v T) ρ k e} :=
        MeasureTheory.measure_union_le _ _
    _ ≤ ENNReal.ofReal pz + ENNReal.ofReal ps := by
        refine add_le_add (le_ofReal_of_toReal_le _ _ ?_) (le_ofReal_of_toReal_le _ _ ?_)
        · rw [uniform_toOuterMeasure_toReal]
          exact zeroAt_prob hz T ρ k e
        · rw [uniform_toOuterMeasure_toReal]
          exact sepAt_prob hs T ρ k e
    _ = ENNReal.ofReal (pz + ps) :=
        (ENNReal.ofReal_add (zeroBound_nonneg hz) (sepBound_nonneg hs)).symm

open Classical in
/-- **The bound at the decision** (G1's form): over the coins `(b, ab)` drawn at the decision
(the law of `drawBAb`), after the opening `f4`, the event `RankAt` has probability at most `pr`,
for every table, seed and key coins. -/
theorem flag2_prob [Nonempty P.OutSeed] {pr : ℝ} (hpr : 0 ≤ pr) (hr : RankBound P pr)
    (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) :
    (ProbComp.uniform (P.Row → ZMod 2) >>= fun b => ProbComp.uniform P.OutSeed >>= fun ab =>
        pure (b, ab)).eval.toOuterMeasure {y | RankAt T ρ k y.1 y.2 (some f4)} ≤
      ENNReal.ofReal pr := by
  refine le_ofReal_of_toReal_le _ _ ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [unif_bind_toReal]
  simp only [unif_bind_toReal, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
  have h := rankAt_prob hpr hr T ρ k (some f4)
  rw [← expect_expect_eq_prod (fun b ab => if RankAt T ρ k b ab (some f4) then (1 : ℝ) else 0)]
    at h
  refine le_of_eq_of_le ?_ h
  refine Finset.expect_congr rfl fun b _ => Finset.expect_congr rfl fun ab _ => ?_
  split_ifs <;> simp

/-- The bound at the decision, for the draws of `decision` itself (`drawOpt none` twice). -/
theorem flag2_prob_drawOpt [Nonempty P.OutSeed] {pr : ℝ} (hpr : 0 ≤ pr) (hr : RankBound P pr)
    (T : P.Table) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) :
    (drawOpt (none : Option (P.Row → ZMod 2)) >>= fun b => drawOpt (none : Option P.OutSeed) >>=
        fun ab => pure (b, ab)).eval.toOuterMeasure {y | RankAt T ρ k y.1 y.2 (some f4)} ≤
      ENNReal.ofReal pr :=
  flag2_prob hpr hr T ρ k f4

end QromOT.BatchOTq.Sender.Back
