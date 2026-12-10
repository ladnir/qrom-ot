module

public import EchoOT.InteractiveSenderWindowExact
public import EchoOT.InteractiveSenderExtracted
import all EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.NativeSenderIdealWindowBound
import all EchoOT.InteractiveSenderExtracted
import all EchoOT.InteractiveSenderWindowExact
import all EchoOT.NativeSenderChoice
import all EchoOT.NativeSenderIdealCursor

/-! Acceptance of the measured first-handoff window in the two timings. -/

public section
namespace EchoOT.InteractiveSender

open Cslib.Quantum LocalUC PackedInstance NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderIdealReplay NativeSenderIdealTiming HonestSimulation
open scoped BigOperators
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)
  {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i+D.oracle.answerWidth i ≤ W)
  (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
  (physical : D.oracle.Address i) (logical : p.Keys i)
  (s : Snapshot (SenderBeforeChoice.Short (instanceAt p B D ports) i A)) (b : Bool)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A
local notation "word" => LocalUC.Instance.publicWord (I) i {0} A
local notation "Start" => handoffStart (I) i A s

variable (base : Tape p B i A) (H : D.oracle.Table i) (xy : p.Keys i × p.Keys i)
  (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

local notation "Base" => labelledTape p B i A base
local notation "Changed" => refreshAddresses p B i A base (SenderLWE.label false (Prod.fst xy) (Prod.snd xy))
local notation "Fresh" => labelledTape p B i A (Changed)
local notation "Updates" => twoWrites D i H (SenderMachine.keys Pr (Base) false) (SenderMachine.keys Pr (Base) true) xy
local notation "G" => Equiv.symm (D.tables i) (SenderLWE.labelledUpdate A (D.tables i H) (labelledSeeds p B i A (Changed)))
local notation "Pfx" => handoffPrefix D i (I) A fits Z Adv room s cap physical logical v unit

variable
  (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
  (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
  (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i)

omit [∀ j, Fintype (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
private theorem refresh_distinct (different : xy.1 ≠ xy.2) :
    ((Changed) false).opposite ≠ ((Changed) true).opposite := by
  change SenderLWE.label false xy.1 xy.2 false ≠ SenderLWE.label false xy.1 xy.2 true
  exact different

include zCap aCap hZ hA in
set_option backward.isDefEq.respectTransparency false in
theorem eager_window (different : xy.1 ≠ xy.2) :
    (∑ h : WindowHistory D i (I) A (W := W) s cap,
      measureProb (windowReadout (R := R) p B D ports i A fits Z Adv room cap physical logical s b
        (addressTape p B i A (Base) xy) ((D.tables i).symm (Updates)) h ((Pfx).branch (Updates) h))
        (windowEvent (R := R) p B D ports i A fits Z Adv room cap s b
          (addressTape p B i A (Base) xy) ((D.tables i).symm (Updates)) h)) =
    eagerPending p B D ports i A Z Adv H s b (Changed) v := by
  have dt : (Fresh).addresses false ≠ (Fresh).addresses true := refresh_distinct p B i A base xy different
  simp only [eagerPending,dt,↓reduceIte]
  rw [refresh_tape,refresh_table]
  simpa only [Equiv.apply_symm_apply] using
    (measured_window_to_replay p B D ports i A fits Z Adv room cap physical logical s b (Fresh) (G) (G)
    zCap aCap hZ hA v unit).trans (eager_window_native p B D ports i A Z Adv s b (Fresh) (G) v)

include zCap aCap hZ hA in
set_option backward.isDefEq.respectTransparency false in
theorem delayed_window (waiting : s.next = .environment ∨ s.sideLeft = 0) (different : xy.1 ≠ xy.2) :
    (∑ h : WindowHistory D i (I) A (W := W) s cap,
      measureProb (windowReadout (R := R) p B D ports i A fits Z Adv room cap physical logical s b
        (addressTape p B i A (Base) xy) ((D.tables i).symm (Updates)) h ((Pfx).branch (D.tables i H) h))
        (windowEvent (R := R) p B D ports i A fits Z Adv room cap s b
          (addressTape p B i A (Base) xy) ((D.tables i).symm (Updates)) h)) =
    NativeVirtualPrelude.accept Z Adv (roleEndpoint p B D ports i A (Fresh) H)
      (InteractiveSender.side p B D ports i A (Fresh)) (synchronize p B D i A (Fresh)) (word)
      (cursorMap (fun _ => chosenState p B i A s.endpoint b) ((Start).restore H)) v := by
  rw [refresh_tape,refresh_table]
  exact (measured_window_to_replay p B D ports i A fits Z Adv room cap physical logical s b (Fresh) H (G)
    zCap aCap hZ hA v unit).trans
      (delayed_window_native p B D ports i A Z Adv s b (Changed) H waiting
        (refresh_distinct p B i A base xy different) v)

end EchoOT.InteractiveSender
