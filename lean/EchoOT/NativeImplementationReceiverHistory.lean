module

public import EchoOT.NativeImplementationReceiverSplitStages
public import EchoOT.NativeImplementationReceiverTape
public import EchoOT.NativeReceiverHybrid
import all EchoOT.NativeReceiverHybrid
import all EchoOT.NativeReceiverTwoKey
import all EchoOT.NativeReceiverFlight
import all EchoOT.NativeImplementationReceiverWhole
import all EchoOT.NativeImplementationReceiverCutScore
import all EchoOT.NativeReplay
import all EchoOT.PackedNativePrefix
import all EchoOT.ProofInterface
import all EchoOT.NativeStage
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature

/-! The measured first-address schedule provides the same retained prefix
history used by the unmasked split experiment. -/

public section
set_option maxRecDepth 4096
namespace EchoOT.NativeImplementation.Receiver

open LocalUC PackedInstance ReceiverMachine NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline
open NativeReplayFlatten NativeVirtualCoupling NativeReceiverHybrid
open scoped BigOperators Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D) (i : ℕ) (pub : p.Matrix i) (H : D.oracle.Table i)
  (ρ : ReceiverMachine.Tape (primitives p B i pub) (SC i))
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z A : Controller D.oracle) (room : Room Z A i W) (j : ℕ)

local notation "I" => instanceAt p B D ports
local notation "Before" => ReceiverBeforeFlight.Short I i pub
local notation "Aft" => ReceiverAfterChallenge.Short I i pub
local notation "M" => macroEndpoint p B D ports i pub
local notation "VStep" => virtualStepper p B D ports i pub ρ
local notation "word" => Instance.publicWord I i {1} pub
local notation "memo" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "plain" => NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)
local notation "idle" => (fun _ : Fin W => false)
local notation "cap" => NativeReceiverTwoKey.layers p D i Z A j
local notation "start" => NativeReceiverTwoKey.start p B D ports i Z A pub
local notation "program" => NativeReceiverFlight.script (R := R) I i pub fits Z A room start
local notation "seen" => observed (R := R) p B D ports i fits Z A room j pub
local notation "read" => firstRead (R := R) p B D ports i pub ρ Z A

noncomputable def initialVirtual : Cursor D.oracle i (Macro p B i pub) :=
  { endpoint := ({},Ideal.initial _ {1}), table := H,
    envLeft := Z.activations.eval i, sideLeft := A.activations.eval i }

omit [∀ j, Fintype (Q j)] in
private theorem post_zero (t : Cursor D.oracle i Aft) :
    accept Z A (ReceiverAfterChallenge.endpoint I i pub) word t (0 : World Z A (R := R) i) = 0 := by
  have accepted := accept_bounds Z A (ReceiverAfterChallenge.endpoint I i pub) word t (0 : World Z A (R := R) i)
  exact le_antisymm (accepted.2.trans (by simp)) accepted.1

private theorem score_zero {X U : Type} [Fintype U] (tree : Tree U X)
    (readout : X → EuclideanSpace ℂ U → ℝ) (zero : ∀ a, readout a 0 = 0) : tree.score readout 0 = 0 := by
  induction tree with
  | leaf a => exact zero a
  | observe _ _ _ ih => simp [Tree.score,ih]

omit [∀ j, Fintype (Q j)] in
theorem firstRead_zero (b : Leaf D.oracle i Before) : read b 0 = 0 := by
  cases b with
  | exhausted => rfl
  | output b => cases b <;> simp [firstRead]
  | pending s q =>
    simp only [firstRead]
    split
    · rfl
    · split
      · exact post_zero p B D ports i pub Z A _
      · apply score_zero
        exact echoRead_zero I i pub ρ (fun _ => false) _ Z A

variable (v : World Z A (R := R) i) (unit : ‖v‖ = 1)
  (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)

include zc ac in
theorem virtual_history_score :
    virtualAccept Z A M VStep word (initialVirtual p B D i pub H Z A) v =
      ∑ h : History (LocalUC.Bits W) cap,
        read ((seen h).restore H) (plain (NativeStage.readback D i addr 0
          ((pre p B D ports i fits Z A room j v unit pub).branch (D.tables i H) h))) := by
  have paired : BeforeAlign p B D ports i pub ((start).restore H) (initialVirtual p B D i pub H Z A) :=
    ⟨before_initial (primitives p B i pub),rfl,rfl,rfl,rfl,rfl⟩
  have equal := whole_virtual_score p B D ports i pub ρ Z A ((start).restore H)
    (initialVirtual p B D i pub H Z A) paired v
  rw [← equal]
  let out := fun (b : Result Before) u => read (b.restore H) (plain u)
  have zero : ∀ b, out b 0 = 0 := by
    intro b
    dsimp only [out]
    rw [map_zero,firstRead_zero]
  have agree (b : Result Before) (ψ : World Z A (R := R) i) : out b (memo ψ) = read (b.restore H) ψ := by
    simp only [out,NativeSenderChoiceState.recover_environmentMemory]
  have native := run_evaluate (ReceiverBeforeFlight.endpoint I i pub) fits Z A word room H rfl
    (NativeReceiverFlight.halt I i pub) ((start).rank+1) start out zero read agree v
  change (program).evaluate _ out (memo v) = _ at native
  have enough : (program).within cap := run_within (R := R) (ReceiverBeforeFlight.endpoint I i pub)
    fits Z A word room (NativeReceiverFlight.halt I i pub) ((start).rank+1) start j zc ac
  have marked := NativeStage.evaluate D i idle addr 0 cap program H (memo v) enough out zero
  calc
    _ = _ := native.symm
    _ = _ := marked
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      unfold NativeReceiverHybrid.observed
      cases (state (Script.control idle) program h).result with
      | none => rfl
      | some b =>
        simp only [Option.map_some,Option.getD_some,out,pre,PackedNativePrefix.toPrefix,
          ProofInterface.Prefix.branch,NativeStage.schedule,NativeStage.prepare]

end EchoOT.NativeImplementation.Receiver
