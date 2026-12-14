module

public import EchoOT.InteractiveSenderTimingReadout
public import EchoOT.InteractiveSenderWindow
public import EchoOT.InteractiveSenderChoiceOwner
import all EchoOT.InteractiveSenderTimingReadout
import all EchoOT.InteractiveSenderColdMeasured
import all EchoOT.InteractiveSenderExtracted
import all EchoOT.InteractiveSenderHandoff
import all EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.NativeSenderChoiceTiming
import all EchoOT.NativeSenderTimingCost

/-! Identify the weighted handoff experiments with the actual extracted
game and the shared logical ideal simulator. -/

public section

namespace EchoOT.InteractiveSender

open Cslib.Quantum LocalUC PackedInstance NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderIdealReplay NativeSenderIdealTiming
open scoped BigOperators
attribute [local instance] Parameters.prime InteractiveSender.receiverFinite

section Score

variable {K Q V Z M U : Type} {w : ℕ}
  [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Z] [Fintype M] [Fintype U]

private theorem scheduled_pairs (pre : ProofInterface.Prefix K Q V Z M w)
    (post : K × K → M → ProofInterface.Workspace K Q Z w →ₗᵢ[ℂ] EuclideanSpace ℂ U)
    (event : K × K → M → Finset U) (table : K × K → ProofInterface.Tables K Q V) (collide : K → ℝ) :
    scheduledScore pre post event table collide =
      𝔼 xy : K × K, if xy.1 = xy.2 then collide xy.1 else
        ∑ h, measureProb (post xy h (pre.branch (table xy) h)) (event xy h) := by
  rw [← Finset.univ_product_univ, Finset.expect_product, scheduledScore, collisionScore,
    ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro a _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro b _
  by_cases tied : a = b <;> simp [tied, measureProb]

end Score

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (Z Adv : Controller D.oracle)
  {R : Type} [Fintype R] {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (room : Room Z Adv i W) (cap : ℕ) (physical : D.oracle.Address i) (logical : p.Keys i)
  (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

local notation "I" => instanceAt p B D ports

local instance timingTableFinite : Fintype (D.oracle.Table i) := by
  let _ := D.oracle.finite i
  infer_instance

/-- Average both timings over the genuine matrix, original oracle and
two independent private labelled tapes. -/
noncomputable def timingScore (early : Bool) : ℝ :=
  𝔼 A : p.Matrix i, ProofInterface.average (D.oracle.sample i) fun H =>
    ProofInterface.average (draw p B i A) fun t =>
      timingSlice p B D ports i A Z Adv fits room cap physical logical H v unit t early

section Slice

variable (A : p.Matrix i) (H : D.oracle.Table i)
  (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
  (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

local notation "Hist" => NativeSenderChoice.Hist (W := W) D i I A Z Adv cap
local notation "Seen" => NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap
local notation "Pick" => NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap
local notation "Mass" => choiceWeight D i I A fits Z Adv room cap physical logical H v unit
local notation "Retained" => choiceResidual D i I A fits Z Adv room cap physical logical H v unit
local notation "Eager" => eagerConditional p B D ports i A Z Adv fits room cap physical logical H v unit
local notation "Late(" t ")" => coldConditional p B D ports i A (labelledTape p B i A t) Z Adv fits room cap physical logical H v unit
local notation "Refresh(" t "," xy ")" => refreshAddresses p B i A t (SenderLWE.label false xy.1 xy.2)

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
private theorem timing_conditional (t : Tape p B i A) (early : Bool) (m : Hist) :
    conditionalScore D i I A fits Z Adv room cap physical logical H v unit
      (fun _ => (SenderMachine.keys (primitives p B i A) (labelledTape p B i A t) false,
        SenderMachine.keys (primitives p B i A) (labelledTape p B i A t) true))
      (timingWindows p B D ports i A Z Adv fits room cap physical logical H v unit t)
      (timingTerminal (R := R) p B D ports i A Z Adv fits room cap) early m =
      𝔼 xy : p.Keys i × p.Keys i,
        if early then Eager (Refresh(t,xy)) m else Late(Refresh(t,xy)) m := by
  cases seen : Seen m with
  | none =>
    cases early <;> simp [conditionalScore,timingTerminal,eagerConditional,coldConditional,seen]
  | some r =>
    cases r with
    | output bit =>
      cases early <;> cases bit <;> simp [conditionalScore,timingTerminal,eagerConditional,coldConditional,seen]
    | exhausted =>
      cases early <;> simp [conditionalScore,timingTerminal,eagerConditional,coldConditional,seen]
    | pending s req =>
      obtain ⟨_,hz,ha⟩ := NativeSenderChoice.observe_pending (R := R) D i I A fits Z Adv room cap m s req seen
      have hUnit := choiceResidual_unit D i I A fits Z Adv room cap physical logical H v unit m
      have owner := observed_choice_owner p B D ports i A fits Z Adv room cap m s req seen
      cases early
      · simp only [conditionalScore,seen,pendingScore,Bool.false_eq_true,↓reduceIte]
        rw [scheduled_pairs]
        apply Finset.expect_congr rfl
        intro xy _
        by_cases different : xy.1 ≠ xy.2
        · rw [ite_eq_right different]
          simp only [coldConditional,seen]
          exact delayed_window p B D ports i A fits Z Adv room cap physical logical s
            ((Pick m).getD false) t H xy (Retained m) hUnit zCap aCap hz ha (.inl owner) different
        · rcases xy with ⟨a,b⟩
          have same : a = b := not_ne_iff.mp different
          subst b
          rw [ite_eq_left rfl]
          rfl
      · simp only [conditionalScore,seen,pendingScore,↓reduceIte]
        rw [scheduled_pairs]
        apply Finset.expect_congr rfl
        intro xy _
        by_cases different : xy.1 ≠ xy.2
        · rw [ite_eq_right different]
          simp only [eagerConditional,seen]
          exact eager_window p B D ports i A fits Z Adv room cap physical logical s
            ((Pick m).getD false) t H xy (Retained m) hUnit zCap aCap hz ha different
        · rcases xy with ⟨a,b⟩
          have same : a = b := not_ne_iff.mp different
          subst b
          rw [ite_eq_left rfl]
          rfl

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
private theorem timing_slice (t : Tape p B i A) (early : Bool) :
    timingSlice p B D ports i A Z Adv fits room cap physical logical H v unit t early =
      ∑ m : Hist, Mass m * (𝔼 xy : p.Keys i × p.Keys i,
        if early then Eager (Refresh(t,xy)) m else Late(Refresh(t,xy)) m) := by
  unfold timingSlice conditionalWeightedWindow
  exact Finset.sum_congr rfl fun m _ => congrArg (Mass m * ·)
    (timing_conditional p B D ports i Z Adv fits room cap physical logical v unit A H zCap aCap t early m)

end Slice

variable
  (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
  (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
theorem timingScore_late :
    timingScore p B D ports i Z Adv fits room cap physical logical v unit false =
      idealScore p B D ports i Z Adv v := by
  rw [idealScore_measured p B D ports i Z Adv v fits room cap physical logical unit zCap aCap]
  unfold timingScore
  apply Finset.expect_congr rfl
  intro A _
  apply congrArg (ProofInterface.average (D.oracle.sample i))
  funext H
  apply congrArg (ProofInterface.average (draw p B i A))
  funext t
  exact timing_slice p B D ports i Z Adv fits room cap physical logical v unit A H zCap aCap t false

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
theorem timingScore_eager :
    timingScore p B D ports i Z Adv fits room cap physical logical v unit true =
      extractionScore p B D ports i fits Z Adv room cap physical logical v unit := by
  rw [extractionScore_eager p B D ports i fits Z Adv room cap physical logical v unit zCap aCap]
  unfold timingScore
  apply Finset.expect_congr rfl
  intro A _
  apply congrArg (ProofInterface.average (D.oracle.sample i))
  funext H
  conv_rhs => rw [refresh_average p B i A]
  apply congrArg (ProofInterface.average (draw p B i A))
  funext t
  rw [timing_slice p B D ports i Z Adv fits room cap physical logical v unit A H zCap aCap t true,
    Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro xy _
  simp only [↓reduceIte,eagerConditional,timingTerminal,eagerHistory]
  cases NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap m with
  | none => simp
  | some r => cases r with
    | pending => rfl
    | output bit => cases bit <;> simp
    | exhausted => simp

end EchoOT.InteractiveSender


