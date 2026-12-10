module

public import EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.NativeSenderIdealWindowBound
import all EchoOT.NativeSenderChoice
import all EchoOT.NativeReplay

/-! Lower the measured handoff-window score back to its actual native tree and residual. -/

public section
namespace EchoOT.InteractiveSender

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayFlatten NativeReplayTimeline NativeReplaySharedActivation NativeReplaySignature
open NativeSenderIdealTiming NativeSenderIdealReplay PackedInstance ProofInterface
open scoped BigOperators
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)
  {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i+D.oracle.answerWidth i ≤ W)
  (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
  (physical : D.oracle.Address i) (logical : p.Keys i)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A

variable (s : Snapshot (SenderBeforeChoice.Short (instanceAt p B D ports) i A)) (b : Bool)
  (tape : SenderMachine.Tape (primitives p B i A)) (H G : D.oracle.Table i)

def rebaseHandoff : Leaf D.oracle i Unit → Leaf D.oracle i (NativeSenderReceipt.St Pr)
  | .output bit => .output bit
  | .exhausted => .exhausted
  | .pending u req => .pending
      (HonestSimulation.cursorMap (fun _ => NativeSenderReceipt.first s.endpoint tape.addresses) {u with table := G}) req

local notation "E" => extractedEndpoint p B D ports i A tape G b
local notation "N" => handoffEndpoint (I) i A
local notation "Raw" => handoffScript (R := R) D i (I) A fits Z Adv room s
local notation "WBudget" => horizon (handoffStart (I) i A s) cap

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem measured_window_to_replay
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i)
    (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1) :
    (∑ h : WindowHistory D i (I) A (W := W) s cap,
      measureProb (windowReadout (R := R) p B D ports i A fits Z Adv room cap physical logical s b tape G h
        ((handoffPrefix D i (I) A fits Z Adv room s cap physical logical v unit).branch (D.tables i H) h))
        (windowEvent (R := R) p B D ports i A fits Z Adv room cap s b tape G h)) =
    (NativeReplay.compile Z Adv (N) ((I).publicWord i {0} A) (beforeHandoff i) ((handoffStart (I) i A s).restore H)).score
      (fun leaf u => NativeReplay.native Z Adv (E) ((I).publicWord i {0} A)
        (rebaseHandoff p B D ports i A s tape G leaf) u) v := by
  let init := handoffStart (I) i A s
  let script := (Raw)
  let pub := (I).publicWord i {0} A
  let lift := environmentMemory (R := R) fits Z Adv room.zMemory room.aMemory
  let recover := NativeSenderChoiceState.recover (R := R) fits Z Adv room.zMemory room.aMemory
  let tab := sessionTable D.oracle i H
  let nativeRead := fun leaf u => NativeReplay.native (R := R) Z Adv (E) pub (rebaseHandoff p B D ports i A s tape G leaf) u
  let read := fun (r : Result Unit) (u : Space fits (Ref W R)) => nativeRead (r.restore H) (recover u)
  have zero (r : Result Unit) : read r 0 = 0 := by
    have nil : recover 0 = 0 := by simp [recover]
    have scoreZero (leaf : Leaf D.oracle i (NativeSenderReceipt.St Pr)) :
        NativeReplay.native (R := R) Z Adv (E) pub leaf 0 = 0 := by
      cases leaf with
      | exhausted => rfl
      | output b => simp [NativeReplay.native]
      | pending cur req =>
        simp only [NativeReplay.native]
        cases go : req.route (E) cur with
        | done b => simp
        | resume t =>
          have h := accept_bounds (R := R) Z Adv (E) pub t 0
          simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
          exact le_antisymm h.2 h.1
    exact (congrArg (nativeRead (r.restore H)) nil).trans (scoreZero _)
  have agree (r : Result Unit) (u : World Z Adv (R := R) i) : read r (lift u) = nativeRead (r.restore H) u := by
    simp only [read,recover,lift,NativeSenderChoiceState.recover_environmentMemory]
  have covers := handoffScript_within (R := R) D i (I) A fits Z Adv room s cap zCap aCap
  have eval := NativeReplayScheduler.run_evaluate (N) fits Z Adv pub room H rfl
    (fun x q => handoffRequest x.sideLeft q) (init.rank+1) init read zero nativeRead agree v
  change script.evaluate tab read (lift v) =
    (NativeReplay.compile Z Adv (N) pub (beforeHandoff i) (init.restore H)).score nativeRead v at eval
  change _ = (NativeReplay.compile Z Adv (N) pub (beforeHandoff i) (init.restore H)).score nativeRead v
  rw [Script.schedule_evaluate (fun _ : Fin W => false) _ script WBudget covers _ zero] at eval
  rw [← eval]
  apply Finset.sum_congr rfl
  intro h _
  let u := residual (Script.control (fun _ : Fin W => false)) script tab (lift v) h
  let pre := handoffPrefix D i (I) A fits Z Adv room s cap physical logical v unit
  have phys : pre.branch (D.tables i H) h = NativeSenderChoiceReadout.attach D i fits physical logical u := by
    unfold pre handoffPrefix PackedNativePrefix.toPrefix ProofInterface.Prefix.branch
    rw [NativeOracleSchedule.branch_domains,Script.schedule,flatten_branch_at]
    rfl
  obtain ⟨ψ,branch,score⟩ := observed_branch_native p B D ports i A fits Z Adv room cap physical logical s b tape G
    zCap aCap H v unit h hZ hA
  have sameU : u = lift ψ := by
    rw [show pre.branch (D.tables i H) h = _ from phys] at branch
    have e := congrArg (NativeSenderChoiceState.dropBus physical ∘
      NativeSenderChoiceState.dropBus (.inl logical : p.Keys i ⊕ Q i)) branch
    simpa only [NativeSenderChoiceReadout.attach,Function.comp_apply,NativeSenderChoiceState.dropBus_attach] using e
  obtain ⟨r,seen⟩ := Script.result_some script (fun _ : Fin W => false) WBudget covers h
  have result : windowResult (R := R) p B D ports i A fits Z Adv room cap s h = r := by
    unfold windowResult
    rw [show (state (Script.control (fun _ : Fin W => false)) (Raw) h).result = some r from seen]
    rfl
  change _ = ((state (Script.control (fun _ : Fin W => false)) script h).result.map (fun r => read r u)).getD 0
  rw [seen,Option.map_some,Option.getD_some,sameU,agree]
  rw [show windowResult (R := R) p B D ports i A fits Z Adv room cap s h = r from result] at score
  exact score.trans (by cases r <;> rfl)

end EchoOT.InteractiveSender
