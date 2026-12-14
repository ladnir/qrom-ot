module

public import EchoOT.InteractiveSenderLate
public import EchoOT.InteractiveSenderExtracted
public import EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.InteractiveSenderColdMeasured
import all EchoOT.InteractiveSenderExtracted
import all EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.NativeSenderIdealCursor

/-! The concrete timing comparison uses the actual eager and late collision
branches and the same extracted continuation after a distinct first flight. -/

public section

namespace EchoOT.InteractiveSender

open Cslib.Quantum LocalUC PackedInstance NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderIdealReplay NativeSenderIdealTiming
open scoped BigOperators
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i) (Z Adv : Controller D.oracle)
  {R : Type} [Fintype R] {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (room : Room Z Adv i W) (cap : ℕ) (physical : D.oracle.Address i) (logical : p.Keys i)
  (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A
local notation "Hist" => NativeSenderChoice.Hist (W := W) D i I A Z Adv cap
local notation "Seen" => NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap
local notation "Pick" => NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap
local notation "Retained" => choiceResidual D i I A fits Z Adv room cap physical logical H v unit

noncomputable def timingTerminal (m : Hist) : ℝ :=
  match Seen m with
  | some (.output true) => 1
  | _ => 0

noncomputable def eagerConditional (t : Tape p B i A) (m : Hist) : ℝ :=
  match Seen m with
  | some (.pending s _) =>
    eagerPending p B D ports i A Z Adv H s ((Pick m).getD false)
      t (Retained m)
  | _ => timingTerminal (R := R) p B D ports i A Z Adv fits room cap m

noncomputable def earlyCollision (t : Tape p B i A) (m : Hist) (a : p.Keys i) : ℝ :=
  eagerConditional p B D ports i A Z Adv fits room cap physical logical H v unit
    (refreshAddresses p B i A t (SenderLWE.label false a a)) m

noncomputable def lateCollision (t : Tape p B i A) (m : Hist) (a : p.Keys i) : ℝ :=
  let t' := refreshAddresses p B i A t (SenderLWE.label false a a)
  coldConditional p B D ports i A (labelledTape p B i A t') Z Adv fits room cap physical logical H v unit m

omit [∀ j, Fintype (Q j)] in
private theorem eager_in_unit_interval (s : Snapshot (NativeSenderChoice.Short D i I A))
    (b : Bool) (t : Tape p B i A) (u : World Z Adv (R := R) i) (hu : ‖u‖ = 1) :
    0 ≤ eagerPending p B D ports i A Z Adv H s b t u ∧
      eagerPending p B D ports i A Z Adv H s b t u ≤ 1 := by
  unfold eagerPending
  dsimp only
  split <;> simpa only [hu,one_pow] using (LocalUC.accept_bounds Z Adv _ _ _ u)

private theorem earlyCollision_interval (t : Tape p B i A) (m : Hist) (a : p.Keys i) :
    0 ≤ earlyCollision p B D ports i A Z Adv fits room cap physical logical H v unit t m a ∧
      earlyCollision p B D ports i A Z Adv fits room cap physical logical H v unit t m a ≤ 1 := by
  cases seen : Seen m with
  | none => simp [earlyCollision,eagerConditional,timingTerminal,seen]
  | some r =>
    cases r with
    | output b => cases b <;> simp [earlyCollision,eagerConditional,timingTerminal,seen]
    | exhausted => simp [earlyCollision,eagerConditional,timingTerminal,seen]
    | pending s req =>
      rw [earlyCollision,eagerConditional,seen]
      exact eager_in_unit_interval p B D ports i A Z Adv H s ((Pick m).getD false)
        (refreshAddresses p B i A t (SenderLWE.label false a a)) (Retained m)
        (choiceResidual_unit D i I A fits Z Adv room cap physical logical H v unit m)

private theorem lateCollision_interval (t : Tape p B i A) (m : Hist) (a : p.Keys i) :
    0 ≤ lateCollision p B D ports i A Z Adv fits room cap physical logical H v unit t m a ∧
      lateCollision p B D ports i A Z Adv fits room cap physical logical H v unit t m a ≤ 1 := by
  unfold lateCollision coldConditional
  cases seen : Seen m with
  | none => norm_num
  | some r =>
    cases r with
    | output b => cases b <;> norm_num
    | exhausted => norm_num
    | pending s req =>
      have hu := choiceResidual_unit D i I A fits Z Adv room cap physical logical H v unit m
      simpa only [hu,one_pow] using (NativeVirtualPrelude.bounds Z Adv _ _ _ _ _ (Retained m))

noncomputable def timingWindows (t : Tape p B i A) (m : Hist) (s : Snapshot (NativeSenderChoice.Short D i I A)) :
    ChoiceWindow (R := R) (U := NativeSenderChoiceReadout.Out (R := R) D i fits
      (NativeSenderChoiceReadout.suffixBudget D i Z Adv cap)) D i I A fits cap s :=
  nativeChoiceWindow (R := R) p B D ports i A fits Z Adv room cap physical logical s ((Pick m).getD false)
    (labelledTape p B i A t) H (earlyCollision p B D ports i A Z Adv fits room cap physical logical H v unit t m)
    (lateCollision p B D ports i A Z Adv fits room cap physical logical H v unit t m) fun a => by
      obtain ⟨e, eu⟩ := earlyCollision_interval p B D ports i A Z Adv fits room cap physical logical H v unit t m a
      obtain ⟨l, lu⟩ := lateCollision_interval p B D ports i A Z Adv fits room cap physical logical H v unit t m a
      exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def timingSlice (t : Tape p B i A) (early : Bool) : ℝ :=
  conditionalWeightedWindow D i I A fits Z Adv room cap physical logical H v unit
    (fun _ => (SenderMachine.keys Pr (labelledTape p B i A t) false,
      SenderMachine.keys Pr (labelledTape p B i A t) true))
    (timingWindows p B D ports i A Z Adv fits room cap physical logical H v unit t)
    (timingTerminal (R := R) p B D ports i A Z Adv fits room cap) early

theorem timingSlice_gap (t : Tape p B i A) :
    |timingSlice p B D ports i A Z Adv fits room cap physical logical H v unit t true -
      timingSlice p B D ports i A Z Adv fits room cap physical logical H v unit t false| ≤
    2 * (((2 * Z.activations.eval i + Adv.activations.eval i + 2) * (cap + 4) : ℕ) : ℝ) *
      Real.sqrt (2 / Fintype.card (p.Keys i)) + (Fintype.card (p.Keys i) : ℝ)⁻¹ := by
  unfold timingSlice
  exact (conditional_weighted_window D i I A fits Z Adv room cap physical logical H v unit _ _ _).trans
    (weighted_charge_le D i I A fits Z Adv room cap physical logical H v unit)

end EchoOT.InteractiveSender


