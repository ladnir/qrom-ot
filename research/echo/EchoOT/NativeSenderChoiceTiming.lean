module

public import EchoOT.NativeSenderIdealWindowBound
import all EchoOT.NativeSenderChoice
import all EchoOT.NativeSenderIdealWindowBound

/-! The choice prefix pays for the timing change only on histories that issue a choice. -/

public section

namespace EchoOT.NativeSenderIdealTiming

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplaySharedActivation ProofInterface
open scoped BigOperators

variable {K Q V Pad : ℕ → Type}
  [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] [∀ j, DecidableEq (K j)] [∀ j, AddCommGroup (K j)]
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)
variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : K i) (H : D.oracle.Table i)
variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

private noncomputable def normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v u : E) : E :=
  if ‖u‖ = 0 then v else ((‖u‖ : ℂ)⁻¹) • u

private theorem normalize_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v u : E) (unit : ‖v‖ = 1) : ‖normalize v u‖ = 1 := by
  unfold normalize
  split
  · exact unit
  · rename_i hn
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ hn]

private theorem normalize_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v u : E) : (‖u‖ : ℂ) • normalize v u = u := by
  by_cases hn : ‖u‖ = 0
  · simp [normalize, norm_eq_zero.mp hn]
  · rw [normalize, ite_eq_right hn, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn), one_smul]

local notation "Earlier" => NativeSenderChoice.Hist (W := W) D i I pub Z Adv cap
local notation "Before" => NativeSenderChoice.Short D i I pub
local notation "choicePrefix" =>
  NativeSenderChoice.measuredPrefix D i I pub fits Z Adv room cap physical logical v unit
local notation "choiceResult" => NativeSenderChoice.observe (R := R) D i I pub fits Z Adv room cap

/-- The Born weight of an earlier native measured history, at the common original table. -/
noncomputable def choiceWeight (m : Earlier) : ℝ := ‖(choicePrefix).branch (D.tables i H) m‖ ^ 2

/-- Resume a choice history with its retained native world. A zero-weight history
can use the incoming unit vector because its continuation contributes zero. -/
noncomputable def choiceResidual (m : Earlier) : World Z Adv (R := R) i :=
  normalize v (NativeSenderChoice.recover D i fits Z Adv room physical logical
    ((choicePrefix).branch (D.tables i H) m))

omit [∀ j, AddCommGroup (K j)] in
theorem choiceResidual_unit (m : Earlier) :
    ‖choiceResidual D i I pub fits Z Adv room cap physical logical H v unit m‖ = 1 :=
  normalize_unit _ _ unit

omit [∀ j, AddCommGroup (K j)] in
/-- The resumed unit vector recovers the original physical branch after scaling
by its prefix norm. Both query buses have been removed in this statement. -/
theorem choiceResidual_scale
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (m : Earlier) :
    (‖(choicePrefix).branch (D.tables i H) m‖ : ℂ) •
      choiceResidual D i I pub fits Z Adv room cap physical logical H v unit m =
    NativeSenderChoice.recover D i fits Z Adv room physical logical ((choicePrefix).branch (D.tables i H) m) := by
  obtain ⟨b, hb⟩ := NativeSenderChoice.observe_some (R := R) D i I pub fits Z Adv room cap zCap aCap m
  have same := congrArg norm
    (NativeSenderChoice.branch_lifted D i I pub fits Z Adv room cap physical logical H v zCap aCap unit m b hb)
  rw [NativeSenderChoice.liftedState, DomainQuery.norm_attach, DomainQuery.norm_attach,
    environmentMemory_norm fits Z Adv room] at same
  rw [same, choiceResidual]
  exact normalize_scale _ _

variable {U : Type} [Fintype U]

/-- Later readouts can depend separately on each earlier native history and
its exact pending snapshot. Off collision, the readout is common to both timings. -/
structure ChoiceWindow (s : Snapshot Before) where
  post : (K i × K i) → WindowHistory D i I pub (W := W) s cap →
    Workspace (K i) (Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth →ₗᵢ[ℂ]
      EuclideanSpace ℂ U
  event : (K i × K i) → WindowHistory D i I pub (W := W) s cap → Finset U
  collisionEarly : K i → ℝ
  collisionLate : K i → ℝ
  collision_bound : ∀ a, |collisionEarly a - collisionLate a| ≤ 1

variable (keys : NativeSenderChoice.Hist (W := W) D i I pub Z Adv cap → K i × K i)
variable (later : NativeSenderChoice.Hist (W := W) D i I pub Z Adv cap →
  (s : Snapshot (NativeSenderChoice.Short D i I pub)) → ChoiceWindow (R := R) (U := U) D i I pub fits cap s)
variable (noChoice : NativeSenderChoice.Hist (W := W) D i I pub Z Adv cap → ℝ)

set_option backward.isDefEq.respectTransparency false in
noncomputable def pendingScore (early : Bool) (m : Earlier) (s : Snapshot Before)
    (read : ChoiceWindow (R := R) (U := U) D i I pub fits cap s) : ℝ := by
  let χ := choiceResidual D i I pub fits Z Adv room cap physical logical H v unit m
  let pre := handoffPrefix D i I pub fits Z Adv room s cap physical logical χ
    (choiceResidual_unit D i I pub fits Z Adv room cap physical logical H v unit m)
  exact if early then
      scheduledScore (Out := U) pre read.post read.event (twoWrites D i H (keys m).1 (keys m).2) read.collisionEarly
    else
      scheduledScore (Out := U) pre read.post read.event (fun _ => D.tables i H) read.collisionLate

/-- Conditional timing readout after an earlier measured history. The address
pair for the handoff is sampled inside `scheduledScore`, after this history. -/
noncomputable def conditionalScore (early : Bool) (m : Earlier) : ℝ :=
  match choiceResult m with
  | some (.pending s _) =>
    pendingScore D i I pub fits Z Adv room cap physical logical H v unit keys early m s (later m s)
  | _ => noChoice m

noncomputable def conditionalWeightedWindow (early : Bool) : ℝ :=
  ∑ m : Earlier, choiceWeight D i I pub fits Z Adv room cap physical logical H v unit m *
    conditionalScore D i I pub fits Z Adv room cap physical logical H v unit keys later noChoice early m

/-- A history that stops without issuing a choice has no timing charge. -/
noncomputable def choiceTimingCharge (m : Earlier) : ℝ :=
  match choiceResult m with
  | some (.pending s _) =>
    2 * (horizon (handoffStart I i pub s) cap : ℝ) * Real.sqrt (2 / Fintype.card (K i)) +
      (Fintype.card (K i) : ℝ)⁻¹
  | _ => 0

theorem conditional_window_gap (m : Earlier) :
    |conditionalScore D i I pub fits Z Adv room cap physical logical H v unit keys later noChoice true m -
      conditionalScore D i I pub fits Z Adv room cap physical logical H v unit keys later noChoice false m| ≤
    choiceTimingCharge (R := R) D i I pub fits Z Adv room cap m := by
  cases h : choiceResult m with
  | none => simp [conditionalScore, choiceTimingCharge, h]
  | some result =>
    cases result <;> simp [conditionalScore, choiceTimingCharge, h, pendingScore]
    rename_i s q
    let read := later m s
    simpa only [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)] using
      first_handoff_scheduled_bound (U := U) D i I pub fits Z Adv room s cap physical logical
        (choiceResidual D i I pub fits Z Adv room cap physical logical H v unit m)
        (choiceResidual_unit D i I pub fits Z Adv room cap physical logical H v unit m) H
        (keys m).1 (keys m).2 read.post read.event read.collisionEarly read.collisionLate read.collision_bound

/-- Average the conditional first-handoff estimates over the actual earlier
native measured histories, retaining their separate snapshot clocks. -/
theorem conditional_weighted_window :
    |conditionalWeightedWindow D i I pub fits Z Adv room cap physical logical H v unit keys later noChoice true -
      conditionalWeightedWindow D i I pub fits Z Adv room cap physical logical H v unit keys later noChoice false| ≤
    ∑ m : Earlier, choiceWeight D i I pub fits Z Adv room cap physical logical H v unit m *
      choiceTimingCharge (R := R) D i I pub fits Z Adv room cap m := by
  unfold conditionalWeightedWindow
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (conditional_window_gap D i I pub fits Z Adv room cap physical logical H v unit keys later noChoice m)
    (sq_nonneg _)

omit [∀ j, AddCommGroup (K j)] in
/-- The native starting clocks bound the weighted charge, since the weights
of the complete earlier measured experiment sum to one. -/
theorem weighted_charge_le :
    (∑ m : Earlier, choiceWeight D i I pub fits Z Adv room cap physical logical H v unit m *
      choiceTimingCharge (R := R) D i I pub fits Z Adv room cap m) ≤
    2 * (((2 * Z.activations.eval i + Adv.activations.eval i + 2) * (cap + 4) : ℕ) : ℝ) *
      Real.sqrt (2 / Fintype.card (K i)) + (Fintype.card (K i) : ℝ)⁻¹ := by
  have total : ∑ m : Earlier, choiceWeight D i I pub fits Z Adv room cap physical logical H v unit m = 1 :=
    (choicePrefix).branch_total (D.tables i H)
  let cost := 2 * (((2 * Z.activations.eval i + Adv.activations.eval i + 2) * (cap + 4) : ℕ) : ℝ) *
      Real.sqrt (2 / Fintype.card (K i)) + (Fintype.card (K i) : ℝ)⁻¹
  change _ ≤ cost
  rw [← one_mul cost, ← total, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  cases h : choiceResult m with
  | none =>
    rw [choiceTimingCharge, h]
    dsimp [cost]
    positivity
  | some result =>
    cases result <;> rw [choiceTimingCharge, h]
    all_goals dsimp [cost]
    all_goals try positivity
    rename_i s q
    have clocks := NativeSenderChoice.observe_pending (R := R) D i I pub fits Z Adv room cap m s q h
    have budget := handoffBudget_le D i I pub Z Adv s cap clocks.2.1 clocks.2.2
    gcongr

end EchoOT.NativeSenderIdealTiming
