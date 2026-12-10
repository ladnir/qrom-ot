module

public import EchoOT.NativeReceiverHybrid
public import EchoOT.NativeReceiverTerminal
import all EchoOT.NativeSchedulerInvariant
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeReceiverTwoKey
import all EchoOT.NativeReceiverTerminal
import all EchoOT.NativeReceiverHybrid
import all EchoOT.PackedNativePrefix
import all EchoOT.NativeReceiverFlight
import all EchoOT.NativeReceiverFlightFold
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverResume
import all EchoOT.NativeReceiverStart
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature
import all EchoOT.NativeStage
import all EchoOT.NativeReplay
import all EchoOT.LocalUC

/-! No-proof branches of the corrupt-receiver hybrid. Termination, withholding and a deliberately colliding address pair retain their exact probabilities. -/
public section
namespace EchoOT.NativeReceiverSkip
open LocalUC PackedInstance NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline NativeReplayFlatten
open NativeReceiverHybrid NativeReceiverFlight
open scoped Classical BigOperators
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
local notation "I" => instanceAt p B D ports
variable (i : ℕ) (pub : p.Matrix i) (H : D.oracle.Table i)
variable (ρ : Real.ReceiverTape (((instanceAt p B D ports).routines i pub).bind H))
  (σ : Real.SenderTape (((instanceAt p B D ports).routines i pub).bind H))
local notation "Before" => ReceiverBeforeFlight.Short I i pub
local notation "RealP" => OracleRoutines.bind (Instance.routines I i pub) H
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z A : Controller D.oracle) (room : Room Z A i W) (j : ℕ)
local notation "cap" => NativeReceiverTwoKey.layers p D i Z A j
local notation "Start" => NativeReceiverTwoKey.start p B D ports i Z A pub
local notation "Prog" => script (R := R) I i pub fits Z A room Start
local notation "idle" => (fun _ : Fin W => false)
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)
local notation "memory" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "plain" => NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
local notation "seen" => observed (R := R) p B D ports i fits Z A room j pub
local notation "fullRead" => NativeReplay.native Z A (Instance.real I i {1} pub H) (Instance.publicWord I i {1} pub)
local notation "realScore" => LocalUC.accept Z A (Instance.real I i {1} pub H) (Instance.publicWord I i {1} pub)

local notation "stageFuel" => (2*Z.activations.eval i + A.activations.eval i+2)
local notation "stageCap" => (stageFuel*(j+4))
local notation "skip" => skipped (R := R) p B D ports i fits Z A room j pub
local notation "method" => noProof (R := R) p B D ports i fits Z A room j pub
local notation "flight" => first (R := R) p B D ports i fits Z A room j pub
local notation "Henc" => ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
local notation "Phys" => NativeReplaySharedActivation.Space fits (Ref W R)
variable (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)

omit [∀ j, Fintype (Q j)] in
theorem pending_valid (h : History (LocalUC.Bits W) cap) (s : Snapshot Before) (q : Request)
    (sel : seen h = .pending s q) :
    (packet I i pub (.pending s q)).isSome = true ∧
      s.envLeft ≤ Z.activations.eval i ∧ s.sideLeft ≤ A.activations.eval i := by
  let M := ReceiverBeforeFlight.endpoint I i pub
  let stop := halt I i pub
  have inv := run_valid (R := R) M fits Z A ((I).publicWord i {1} pub) room rfl stop ((Start).rank+1) Start
  have attained : (state (Script.control idle) Prog h).result = some (.pending s q) := by
    unfold NativeReceiverHybrid.observed at sel
    cases e : (state (Script.control idle) Prog h).result with
    | none => rw [e] at sel; contradiction
    | some b => rw [e] at sel; exact congrArg some sel
  exact (Script.every_result _ Prog idle inv h (.pending s q) attained)

omit [∀ j, Fintype (Q j)] in
theorem pending_clocks (h : History (LocalUC.Bits W) cap) (s : Snapshot Before) (q : Request)
    (sel : seen h = .pending s q) :
    s.envLeft ≤ Z.activations.eval i ∧ s.sideLeft ≤ A.activations.eval i :=
  (pending_valid p B D ports i pub fits Z A room j h s q sel).2

include zc ac in
theorem score (h : History (LocalUC.Bits W) cap) (u : Phys) :
    (method).accept Henc h none (NativeStage.prepare D i addr 0 u) =
      (skip h).evaluate (NativeOracleSchedule.native D i H) (fun b v =>
        if decision (some b) then ‖v‖ ^ 2 else 0) u := by
  let bit := fun b : Result (ReceiverAfterChallenge.Short I i pub) => decision (some b)
  have eq : decision = fun x => (x.map bit).getD false := by funext x; cases x <;> rfl
  have cover : (skip h).within stageCap := by
    unfold skipped
    cases e : seen h with
    | output | exhausted => trivial
    | pending s q => exact NativeReceiverSegments.runFrom_within I i pub fits Z A room stageFuel j zc ac _ _
  change (∑ t, Cslib.Quantum.measureProb (MeasuredQueries.branch _ _ (NativeStage.marked D i idle addr 0 stageCap
    (skip h) decision) t) (if t.2 then Finset.univ else ∅)) = _
  rw [eq]
  exact NativeStage.accept_marked D i idle addr 0 stageCap _ H u cover bit

include zc ac in
theorem collision (h : History (LocalUC.Bits W) cap) (s : Snapshot Before) (q : Request)
    (sel : seen h = .pending s q) (t : Real.Branches (p.Keys i)) (issued : flight h = some t)
    (equal : t false = t true) (v : World Z A (R := R) i) :
    (method).accept Henc h none (NativeStage.prepare D i addr 0 (memory v)) =
      fullRead (actualLeaf I i pub H ρ σ (.pending s q)) v := by
  obtain ⟨ec,sc⟩ := pending_clocks p B D ports i pub fits Z A room j h s q sel
  have enough : (NativeReceiverStart.aborted I i pub s t).rank < stageFuel := by
    change 2 * s.envLeft + (s.sideLeft-1) + (if s.next = .side then 1 else 0) < stageFuel
    split <;> omega
  have raw : packet I i pub (.pending s q) = some t := by
    unfold NativeReceiverHybrid.first at issued
    erw [sel] at issued
    exact issued
  have real := NativeReceiverStart.consume_equal I i pub H ρ σ s q t raw equal
  rw [score p B D ports i pub H fits Z A room j zc ac h (memory v)]
  unfold skipped
  erw [sel,issued]
  have endScore := NativeReceiverSegments.terminal_score I i pub H ρ σ fits Z A room stageFuel
    (NativeReceiverStart.aborted I i pub s t) rfl enough v
  change _ = NativeReplay.native Z A _ _ (actualLeaf I i pub H ρ σ (.pending s q)) v
  simp only [actualLeaf,Result.restore,NativeCutMap.leafMap,NativeReplay.native]
  unfold NativeReceiverStart.original at real
  erw [real]
  have bits : @decision (ReceiverAfterChallenge.Short I i pub) = NativeReceiverSegments.decision I i pub := by
    funext x
    rcases x with _ | (_ | _ | _) <;> rfl
  rw [bits]
  calc
    _ = _ := endScore
    _ = _ := congrArg (fun c => realScore c v) (NativeReceiverStart.aborted_eq I i pub H ρ σ s t)

end EchoOT.NativeReceiverSkip
