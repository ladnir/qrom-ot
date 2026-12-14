module

public import EchoOT.InteractiveSenderCold
public import EchoOT.NativeSenderChoiceTiming
import all EchoOT.LocalUC
import all EchoOT.HonestSimulationContext
import all EchoOT.InteractiveSender
import all EchoOT.InteractiveSenderCold
import all EchoOT.NativeSenderChoiceTiming
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderChoice
import all EchoOT.NativePreludeCut
import all EchoOT.NativeSenderIdealWindow
import all EchoOT.SenderBeforeChoice

/-! Resolve each measured choice history into the actual ideal continuation. -/

public section

namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeReplay NativeVirtualPrelude NativeVirtualCoupling
open NativeSenderIdealReplay NativeSenderIdealTiming HonestSimulation
open NativeReplayActors NativeReplayScheduler NativeReplayTimeline NativeReplaySharedActivation
open Finset
open scoped BigOperators
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

local notation "I" => instanceAt p B D ports
local notation "P" => primitives p B i A
local notation "N" => SenderBeforeChoice.endpoint I i A
local notation "word" => Instance.publicWord I i {0} A

set_option backward.isDefEq.respectTransparency false in
omit [∀ j, Fintype (Q j)] in
theorem decoded_choice (q : Request) (b : Bool) (h : NativeSenderChoice.decode D i I A q = some b) :
    ∃ raw, q = .environment (.party 1 raw) ∧ (Instance.partyInput I i A).decode raw = some (.choose b) := by
  cases q with
  | environment a =>
    cases a with
    | party j raw =>
      cases hraw : (Instance.partyInput I i A).decode raw with
      | none => simp [NativeSenderChoice.decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, hraw] at h
      | some cmd =>
        cases cmd <;>
          simp [NativeSenderChoice.decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, hraw,
            SenderBeforeChoice.cut] at h
        rename_i c
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨raw,rfl,hraw⟩
    | _ => simp [NativeSenderChoice.decode, NativeCutMap.decoded] at h
  | side a =>
    cases a with
    | party j raw =>
      cases hraw : (Instance.partyInput I i A).decode raw <;>
        simp [NativeSenderChoice.decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, hraw,
          SenderBeforeChoice.cut] at h
    | schedule raw =>
      cases hraw : (Instance.realQuery I i A).decode raw <;>
        simp [NativeSenderChoice.decode, NativeCutMap.decoded, SenderBeforeChoice.endpoint, hraw,
          SenderBeforeChoice.cut] at h
    | _ => simp [NativeSenderChoice.decode, NativeCutMap.decoded] at h

variable (tape : SenderMachine.Tape (primitives p B i A))
  (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
  {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (room : Room Z Adv i W) (cap : ℕ)
  (physical : D.oracle.Address i) (logical : p.Keys i) (H : D.oracle.Table i)
  (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
  (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
  (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

local notation "M" => roleEndpoint p B D ports i A tape H
local notation "S" => InteractiveSender.side p B D ports i A tape
local notation "prep" => synchronize p B D i A tape
local notation "current" => NativeSenderChoice.start D i I A Z Adv
local notation "histories" => NativeSenderChoice.Hist (W := W) D i I A Z Adv cap
local notation "observe" => NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap
local notation "retained" => choiceResidual D i I A fits Z Adv room cap physical logical H v unit
local notation "mass" => choiceWeight D i I A fits Z Adv room cap physical logical H v unit
local notation "mprefix" => NativeSenderChoice.measuredPrefix D i I A fits Z Adv room cap physical logical v unit
local notation "finish" => fillCut (R := R) Z Adv M S prep word (beforeMap p B i A)

omit [∀ j, Fintype (Q j)] in
private theorem fill_smul (b : Leaf D.oracle i (NativeSenderChoice.Short D i I A))
    (u : World Z Adv (R := R) i) (z : ℂ) :
    finish b (z • u) = ‖z‖ ^ 2 * finish b u := by
  cases b with
  | output bit =>
    cases bit <;> simp [fillCut,norm_smul,mul_pow]
  | exhausted => simp [fillCut]
  | pending t q =>
    cases q with
    | side a => exact NativeVirtualPrelude.accept_smul _ _ _ _ _ _ _ _ _
    | environment a =>
      simp only [fillCut]
      split
      · rename_i bit _
        cases bit <;> simp [norm_smul,mul_pow]
      · exact NativeVirtualPrelude.accept_smul _ _ _ _ _ _ _ _ _

omit [∀ j, Fintype (Q j)] in
private theorem fill_zero (b : Leaf D.oracle i (NativeSenderChoice.Short D i I A)) :
    finish b 0 = 0 := by
  simpa using fill_smul p B D ports i A tape Z Adv (R := R) H b 0 0

set_option backward.isDefEq.respectTransparency false in
include zCap aCap in
/-- Factor the actual ideal interaction through its measured cold prefix. -/
theorem cold_measured_fill :
    NativeVirtualPrelude.accept Z Adv M S prep word (cursorMap (beforeMap p B i A) ((current).restore H)) v =
      ∑ h : histories, ((observe h).map (fun b => finish (b.restore H)
        (NativeSenderChoice.recover D i fits Z Adv room physical logical
          ((mprefix).branch (D.tables i H) h)))).getD 0 := by
  rw [← cold_score p B D ports i A tape Z Adv H ((current).restore H) v]
  let read := fun b u => finish (NativeReplayScheduler.Result.restore (O := D.oracle) H b)
    (NativeSenderChoiceState.recover fits Z Adv room.zMemory room.aMemory u)
  have nozero : ∀ b, read b 0 = 0 := by
    intro b
    unfold read
    rw [map_zero,fill_zero]
  have correct := NativeReplayScheduler.run_evaluate N fits Z Adv word room H rfl
    (NativeSenderChoice.stop D i I A) ((current).rank+1) current read nozero finish
    (fun b u => by
      unfold read
      rw [NativeSenderChoiceState.recover_environmentMemory]) v
  have ranks := Snapshot.restore_rank current H
  rw [← ranks] at correct
  have stop_eq : (fun s q => NativeSenderChoice.stop D i I A (Snapshot.capture s) q) =
      SenderBeforeChoice.stop I i A := by
    funext s q
    exact NativeSenderChoice.stop_native D i I A s q
  rw [stop_eq] at correct
  rw [← correct, ranks]
  change (NativeSenderChoice.script (R := R) D i I A fits Z Adv room).evaluate _ read _ = _
  rw [Script.schedule_evaluate _ _ _ _
    (NativeSenderChoice.script_within (R := R) D i I A fits Z Adv room cap zCap aCap) read nozero]
  apply sum_congr rfl
  intro h _
  simp only [NativeSenderChoice.recover_branch]
  rfl

/-- The actual continuation cursor after the measured honest choice.
It keeps both clocks and the original oracle table until the next side
action. -/
noncomputable def afterChoice (s : Snapshot (NativeSenderChoice.Short D i I A)) (b : Bool) :
    Cursor D.oracle i (State p B i A) :=
  cursorMap (fun _ => (beforeState p B i A s.endpoint, NativeSenderIdealReplay.chosen P b))
    ((handoffStart I i A s).restore H)

set_option backward.isDefEq.respectTransparency false in
/-- Branch-local continuation of the logical corrupt-sender simulator.
Earlier successful output has acceptance one on a unit residual, and
earlier rejection or exhaustion has acceptance zero. -/
noncomputable def coldConditional (h : histories) : ℝ :=
  match observe h with
  | some (.pending s _) => NativeVirtualPrelude.accept Z Adv M S prep word
      (afterChoice p B D ports i A H s
        ((NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap h).getD false))
      (retained h)
  | some (.output bit) => if bit then 1 else 0
  | _ => 0

set_option backward.isDefEq.respectTransparency false in
include zCap aCap in
/-- The ideal corrupt-sender score is the actual measured choice law,
with its original joint quantum state resumed at each pending choice.
The sum includes all earlier outputs and timeouts. -/
theorem cold_measured :
    NativeVirtualPrelude.accept Z Adv M S prep word
      (cursorMap (beforeMap p B i A) ((current).restore H)) v =
        ∑ h : histories, mass h * coldConditional p B D ports i A tape Z Adv fits room cap
          physical logical H v unit h := by
  rw [cold_measured_fill p B D ports i A tape Z Adv fits room cap physical logical H v unit zCap aCap]
  apply sum_congr rfl
  intro h _
  obtain ⟨result, found⟩ := NativeSenderChoice.observe_some (R := R) D i I A fits Z Adv room cap zCap aCap h
  simp only [coldConditional, found, Option.map_some, Option.getD_some]
  rw [← choiceResidual_scale D i I A fits Z Adv room cap physical logical H v unit zCap aCap h,
    fill_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  simp only [choiceWeight]
  congr 1
  cases result with
  | output bit =>
    simp only [Result.restore, fillCut, choiceResidual_unit D i I A fits Z Adv room cap physical logical H v unit h,
      one_pow]
  | exhausted => rfl
  | pending s req =>
    have live := (NativeSenderChoice.observe_pending (R := R) D i I A fits Z Adv room cap h s req found).1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp live
    have pick : (NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap h).getD false = b := by
      unfold NativeSenderChoice.choice
      rw [found]
      exact congrArg (fun out : Option Bool => out.getD false) hb
    obtain ⟨raw, rfl, rawChoice⟩ := decoded_choice p B D ports i A req b hb
    rw [pick]
    simp only [Result.restore, fillCut]
    rw [cold_choice p B D ports i A tape H (s.restore H) raw b rawChoice]
    rfl

set_option backward.isDefEq.respectTransparency false in
omit [∀ j, Fintype (Q j)] in
/-- The runtime-free shared sender arm starts at the same endpoint,
table, mailbox and clocks as the cold measured prefix. -/
theorem cold_initial :
    cursorMap (beforeMap p B i A) ((current).restore H) =
      { endpoint := InteractiveSender.initial p B i A, table := H,
        envLeft := Z.activations.eval i, sideLeft := Adv.activations.eval i } := by
  have empty : beforeState p B i A ({} : SenderBeforeChoice.St P) = {} := by
    unfold beforeState
    congr 1
    exact Array.map_empty
  simp only [beforeMap, InteractiveSender.initial, NativeSenderChoice.start, Snapshot.restore,
    cursorMap, empty]
end EchoOT.InteractiveSender






