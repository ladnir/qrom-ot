module

public import EchoOT.NativeSenderIdealConfirmation
public import EchoOT.NativeSenderChoiceTiming
import all EchoOT.NativeSenderIdealWindowBound
import all EchoOT.NativeSenderChoiceTiming
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderChoiceReadout
import all EchoOT.PackedNativePrefix
import all EchoOT.ProofInterface
import all EchoOT.NativeReplayScheduler

/-! The timing window uses an actual extracted native continuation as its readout. -/

public section

namespace EchoOT.NativeSenderIdealTiming

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplaySharedActivation NativeReplayFlatten
open NativeSenderChoiceReadout NativeSenderIdealReplay NativeSenderReceipt
open PackedInstance ProofInterface SenderProgramming
open NativeReplaySignature (sessionTable)
open HonestSimulation (cursorMap)
open NativeSenderChoicePacked (Instance)
open scoped BigOperators

attribute [local instance] Parameters.prime
variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)
variable (s : Snapshot (SenderBeforeChoice.Short (Instance p B D ports) i A)) (b : Bool)
variable (tape : SenderMachine.Tape (primitives p B i A))
variable (G : D.oracle.Table i)

local notation "I" => Instance p B D ports
local notation "E" => extractedEndpoint p B D ports i A tape G b
local notation "F" => firstSnapshot I i A s tape.addresses
local notation "depth" => suffixBudget D i Z Adv cap

def installWindow {P : Type} (state : P) (cursor : Snapshot Unit) : Snapshot P :=
  ⟨state,cursor.next,cursor.mail,cursor.envLeft,cursor.sideLeft⟩

/-- Resume the concrete endpoint on the pending decoded action. A completed
window outputs its existing result and makes no further activation. -/
noncomputable def afterWindow (r : NativeReplayScheduler.Result Unit) :
    Timeline fits (Ref W R) (NativeReplayScheduler.Result (St (primitives p B i A))) :=
  match r with
  | .exhausted => .terminal .exhausted
  | .output bit => .terminal (.output bit)
  | .pending u req =>
    match dispatch E (installWindow (F).endpoint u) req with
    | .inl bit => .terminal (.output bit)
    | .inr t => NativeReplayScheduler.run E fits Z Adv ((I).publicWord i {0} A) room
      (fun _ _ => false) (t.rank+1) t

variable (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
variable (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

include zCap aCap in
omit [∀ j, Fintype (Q j)] in
set_option backward.isDefEq.respectTransparency false in
private theorem afterWindow_within (r : NativeReplayScheduler.Result Unit)
    (valid : Result.valid (fun h q => handoffRequest h.sideLeft q) (handoffStart I i A s) r)
    (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i) :
    (afterWindow (R := R) p B D ports i A fits Z Adv room s b tape G r).within depth := by
  cases r with
  | output | exhausted => trivial
  | pending u req =>
    have z : u.envLeft ≤ Z.activations.eval i := valid.2.1.trans ((Nat.sub_le _ _).trans hZ)
    have a : u.sideLeft ≤ Adv.activations.eval i := valid.2.2.trans hA
    simp only [afterWindow]
    split
    · trivial
    · rename_i t go
      have clock := dispatch_clocks E rfl (installWindow (F).endpoint u) t req go
      exact Script.within_mono _
        (NativeReplayScheduler.run_within E fits Z Adv ((I).publicWord i {0} A) room
          (fun _ _ => false) (t.rank+1) t cap zCap aCap)
        (NativeSenderExtraction.horizon_within p B D ports i A Z Adv cap t
          (clock.1.trans z) (clock.2.trans a))

omit [∀ j, Fintype (Q j)] in
set_option backward.isDefEq.respectTransparency false in
private theorem afterWindow_evaluate (r : NativeReplayScheduler.Result Unit)
    (v : World Z Adv (R := R) i) :
    (afterWindow (R := R) p B D ports i A fits Z Adv room s b tape G r).evaluate (sessionTable D.oracle i G)
      (fun t u => if t.accepted then ‖u‖ ^ 2 else 0)
      (environmentMemory fits Z Adv room.zMemory room.aMemory v) =
    NativeReplay.native Z Adv E ((I).publicWord i {0} A)
      (NativeCutMap.leafMap (fun _ : Unit => (F).endpoint) (r.restore G)) v := by
  cases r with
  | exhausted => rfl
  | output bit =>
    simp only [afterWindow,Script.evaluate,Result.accepted,Result.restore,NativeCutMap.leafMap,
      NativeReplay.native,environmentMemory_norm fits Z Adv room]
  | pending u req =>
    let cur := installWindow (F).endpoint u
    have routed := dispatch_native E rfl G cur req
    have sameCursor : cursorMap (fun _ : Unit => (F).endpoint) (u.restore G) = cur.restore G := by
      cases u
      rfl
    simp only [afterWindow,Result.restore,NativeCutMap.leafMap,NativeReplay.native,sameCursor]
    rw [routed]
    dsimp only [cur]
    cases go : dispatch E (installWindow (F).endpoint u) req with
    | inl bit =>
      simp only [Script.evaluate,Result.accepted,environmentMemory_norm fits Z Adv room]
    | inr t =>
      exact evaluate_accept E fits Z Adv ((I).publicWord i {0} A) room G rfl t v

noncomputable def windowResult
    (h : WindowHistory D i I A (W := W) s cap) : NativeReplayScheduler.Result Unit :=
  ((state (Script.control (fun _ : Fin W => false))
    (handoffScript (R := R) D i I A fits Z Adv room s) h).result).getD .exhausted

noncomputable def windowReadout (h : WindowHistory D i I A (W := W) s cap) :=
  readout (R := R) D i fits physical logical depth
    (afterWindow (R := R) p B D ports i A fits Z Adv room s b tape G
      (windowResult (R := R) p B D ports i A fits Z Adv room cap s h)) (D.tables i G)

noncomputable def windowEvent (h : WindowHistory D i I A (W := W) s cap) :=
  event (R := R) D i fits depth
    (afterWindow (R := R) p B D ports i A fits Z Adv room s b tape G
      (windowResult (R := R) p B D ports i A fits Z Adv room cap s h)) Result.accepted

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed-budget isometric readout implements the actual extracted native
suffix on each observed history of the timing window. -/
theorem window_readout (h : WindowHistory D i I A (W := W) s cap)
    (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i)
    (v : World Z Adv (R := R) i) :
    let r := windowResult (R := R) p B D ports i A fits Z Adv room cap s h
    measureProb (windowReadout (R := R) p B D ports i A fits Z Adv room cap physical logical s b tape G h
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)))
      (windowEvent (R := R) p B D ports i A fits Z Adv room cap s b tape G h) =
    NativeReplay.native Z Adv E ((I).publicWord i {0} A)
      (NativeCutMap.leafMap (fun _ : Unit => (F).endpoint) (r.restore G)) v := by
  let M := handoffEndpoint I i A
  let initial := handoffStart I i A s
  let script := handoffScript (R := R) D i I A fits Z Adv room s
  let r := windowResult (R := R) p B D ports i A fits Z Adv room cap s h
  have all := NativeReplayScheduler.run_valid (R := R) M fits Z Adv ((I).publicWord i {0} A) room
    rfl (fun h q => handoffRequest h.sideLeft q) (initial.rank+1) initial
  have covers := handoffScript_within (R := R) D i I A fits Z Adv room s cap zCap aCap
  obtain ⟨leaf,seen⟩ := Script.result_some script (fun _ : Fin W => false) _ covers h
  have actual : r = leaf := by
    unfold r windowResult
    rw [show (state (Script.control (fun _ : Fin W => false)) script h).result = some leaf from seen]
    rfl
  have ok : Result.valid (fun h q => handoffRequest h.sideLeft q) initial r := by
    rw [actual]
    exact Script.every_result _ _ _ all h leaf seen
  let tail := afterWindow (R := R) p B D ports i A fits Z Adv room s b tape G r
  have rightSize := afterWindow_within (R := R) p B D ports i A fits Z Adv room cap s b tape G
    zCap aCap r ok hZ hA
  exact (readout_exact D i fits physical logical depth tail G rightSize Result.accepted
    (environmentMemory fits Z Adv room.zMemory room.aMemory v)).trans
    (afterWindow_evaluate p B D ports i A fits Z Adv room s b tape G r v)

include zCap aCap in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The window's measured branch is the original joint world with clean
query buses. Its physical state may remain entangled with the reference. -/
theorem window_branch (initialTable : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (h : WindowHistory D i I A (W := W) s cap) :
    let P := handoffPrefix D i I A fits Z Adv room s cap physical logical v unit
    let u := P.branch (D.tables i initialTable) h
    ∃ ψ : World Z Adv (R := R) i,
      u = attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) := by
  let root := handoffStart I i A s
  let M := handoffEndpoint I i A
  let raw := handoffScript (R := R) D i I A fits Z Adv room s
  let budget := horizon root cap
  let lift := environmentMemory (R := R) fits Z Adv room.zMemory room.aMemory
  let recover := NativeSenderChoiceState.recover (R := R) fits Z Adv room.zMemory room.aMemory
  let d := fun u => ‖u - lift (recover u)‖ ^ 2
  let tab := sessionTable D.oracle i initialTable
  have nneg (u : Space fits (Ref W R)) : 0 ≤ d u := sq_nonneg _
  have origin : lift 0 = 0 := norm_eq_zero.mp (by
    change ‖environmentMemory fits Z Adv room.zMemory room.aMemory (0 : World Z Adv (R := R) i)‖ = 0
    rw [environmentMemory_norm fits Z Adv room,norm_zero])
  have dzero : d 0 = 0 := by simp [d,recover,origin]
  have ev := NativeReplayScheduler.run_evaluate M fits Z Adv ((I).publicWord i {0} A) room initialTable rfl
    (fun h q => handoffRequest h.sideLeft q) (root.rank+1) root (fun _ u => d u) (fun _ => dzero)
    (fun _ _ => 0) (fun _ u => by simp [d,lift,recover,NativeSenderChoiceState.recover_environmentMemory]) v
  have score_zero (T : Tree (Joint Z Adv i R) (Leaf D.oracle i Unit)) (u : World Z Adv (R := R) i) :
      T.score (fun _ _ => 0) u = 0 := by
    induction T generalizing u with
    | leaf _ => rfl
    | observe _ _ _ ih => simp [Tree.score,ih]
  rw [score_zero] at ev
  change raw.evaluate tab (fun _ u => d u) (lift v) = 0 at ev
  have covers := handoffScript_within (R := R) D i I A fits Z Adv room s cap zCap aCap
  rw [Script.schedule_evaluate _ _ raw budget covers _ (fun _ => dzero)] at ev
  let u := fun l : WindowHistory D i I A (W := W) s cap =>
    residual (Script.control (fun _ : Fin W => false)) raw tab (lift v) l
  let term := fun l : WindowHistory D i I A (W := W) s cap =>
    ((state (Script.control (fun _ : Fin W => false)) raw l).result.map (fun _ => d (u l))).getD 0
  have total : ∑ l, term l = 0 := ev
  have term_nonneg (l : WindowHistory D i I A (W := W) s cap) : 0 ≤ term l := by
    unfold term
    cases (state (Script.control (fun _ : Fin W => false)) raw l).result <;> simp [nneg]
  have small := (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => term_nonneg j) (Finset.mem_univ h)).trans_eq total
  obtain ⟨answer,seen⟩ := Script.result_some raw (fun _ : Fin W => false) budget covers h
  have selected : term h = d (u h) := by unfold term; rw [seen]; rfl
  rw [selected] at small
  have squared : ‖u h - lift (recover (u h))‖ ^ 2 = 0 := le_antisymm small (nneg _)
  have canonical : u h = lift (recover (u h)) :=
    sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using squared)))
  refine ⟨recover (u h),?_⟩
  unfold handoffPrefix PackedNativePrefix.toPrefix ProofInterface.Prefix.branch
  rw [NativeOracleSchedule.branch_domains,Script.schedule,flatten_branch_at]
  have physicalTable : NativeOracleSchedule.native D i initialTable = tab := rfl
  rw [physicalTable]
  change attach D i fits physical logical (u h) =
    attach D i fits physical logical (lift (recover (u h)))
  exact congrArg (attach D i fits physical logical) canonical

include zCap aCap in
set_option backward.isDefEq.respectTransparency false in
/-- The timing estimate evaluates its post-handoff readout on the exact
joint residual of the measured prefix, for either initial oracle table. -/
theorem observed_branch_native (initialTable : D.oracle.Table i)
    (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1) (h : WindowHistory D i I A (W := W) s cap)
    (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i) :
    let P := handoffPrefix D i I A fits Z Adv room s cap physical logical v unit
    let u := P.branch (D.tables i initialTable) h
    let r := windowResult (R := R) p B D ports i A fits Z Adv room cap s h
    ∃ ψ : World Z Adv (R := R) i,
      u = attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) ∧
      measureProb (windowReadout (R := R) p B D ports i A fits Z Adv room cap physical logical s b tape G h u)
        (windowEvent (R := R) p B D ports i A fits Z Adv room cap s b tape G h) =
      NativeReplay.native Z Adv E ((I).publicWord i {0} A)
        (NativeCutMap.leafMap (fun _ : Unit => (F).endpoint) (r.restore G)) ψ := by
  obtain ⟨ψ,exactState⟩ := window_branch p B D ports i A fits Z Adv room cap physical logical s zCap aCap
    initialTable v unit h
  dsimp only at exactState ⊢
  refine ⟨ψ,exactState,?_⟩
  rw [exactState]
  exact window_readout p B D ports i A fits Z Adv room cap physical logical s b tape G zCap aCap h hZ hA ψ

section Weighted

variable (H : D.oracle.Table i)

def addressTape (tape : SenderMachine.Tape (primitives p B i A)) (pair : p.Keys i × p.Keys i) :
    SenderMachine.Tape (primitives p B i A) :=
  {tape with addresses := fun j => if j then pair.2 else pair.1}

private noncomputable def programmed (pair : p.Keys i × p.Keys i) :=
  (D.tables i).symm (twoWrites D i H
    (SenderMachine.keys (primitives p B i A) tape false) (SenderMachine.keys (primitives p B i A) tape true) pair)

/-- Off collision, both timing games continue with the same programmed table
and the native suffix of the extracted endpoint. -/
noncomputable def nativeChoiceWindow (early late : p.Keys i → ℝ) (collision : ∀ a, |early a - late a| ≤ 1) :
    ChoiceWindow (R := R) (U := NativeSenderChoiceReadout.Out (R := R) D i fits depth) D i I A fits cap s where
  post pair := windowReadout (R := R) p B D ports i A fits Z Adv room cap physical logical s b
    (addressTape p B i A tape pair) (programmed p B D i A tape H pair)
  event pair := windowEvent (R := R) p B D ports i A fits Z Adv room cap s b
    (addressTape p B i A tape pair) (programmed p B D i A tape H pair)
  collisionEarly := early
  collisionLate := late
  collision_bound := collision

local notation "Earlier" => NativeSenderChoice.Hist (W := W) D i I A Z Adv cap

variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

/-- The conditional native timing comparison uses the concrete extracted
post-handoff programs and charges the earlier live measured history once. -/
theorem weighted_native_timing
    (early late : Earlier → p.Keys i → ℝ)
    (collision : ∀ m a, |early m a - late m a| ≤ 1)
    (noChoice : Earlier → ℝ) :
    let keys := fun _ : Earlier => (SenderMachine.keys (primitives p B i A) tape false,
      SenderMachine.keys (primitives p B i A) tape true)
    let windows := fun m u => nativeChoiceWindow (R := R) p B D ports i A fits Z Adv room cap physical logical u
      ((NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap m).getD false)
      tape H (early m) (late m) (collision m)
    |conditionalWeightedWindow D i I A fits Z Adv room cap physical logical H v unit keys windows noChoice true -
      conditionalWeightedWindow D i I A fits Z Adv room cap physical logical H v unit keys windows noChoice false| ≤
    2 * (((2 * Z.activations.eval i + Adv.activations.eval i + 2) * (cap + 4) : ℕ) : ℝ) *
      Real.sqrt (2 / Fintype.card (p.Keys i)) + (Fintype.card (p.Keys i) : ℝ)⁻¹ := by
  dsimp only
  exact (conditional_weighted_window D i I A fits Z Adv room cap physical logical H v unit _ _ noChoice).trans
    (weighted_charge_le D i I A fits Z Adv room cap physical logical H v unit)

end Weighted

end EchoOT.NativeSenderIdealTiming
