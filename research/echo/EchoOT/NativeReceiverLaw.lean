module

public import EchoOT.NativeReceiverHybrid
public import EchoOT.NativeReceiverTerminal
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

/-! Fixed-table and fixed-tape entry to the corrupt-receiver proof.
The quantum residual and both clocks cross the observed first flight exactly once. -/
public section
namespace EchoOT.NativeReceiverLaw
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

noncomputable local instance : AddCommGroup ((I).K i) := (I).group i

noncomputable def rawTail (b : Result Before) (u : World Z A (R := R) i) : ℝ :=
  match b with
  | .output bit => if bit then ‖u‖^2 else 0
  | .exhausted => 0
  | .pending s _ =>
    match packet I i pub b with
    | none => fullRead (actualLeaf I i pub H ρ σ b) u
    | some t =>
      if t false = t true then realScore (NativeReceiverStart.original I i pub H ρ σ (NativeReceiverStart.reject I i pub s)) u
      else realScore (NativeReceiverSegments.cursor I i pub H ρ σ (NativeReceiverStart.post I i pub s t
        (Real.challengeCiphertexts (RealP) t σ) (Real.proofFor (RealP) t σ))) u

local notation "tailAt" => rawTail p B D ports i pub H ρ σ Z A

omit [∀ j, Fintype (Q j)] in
theorem rawTail_eq (b : Result Before) (u : World Z A (R := R) i) :
    tailAt b u = fullRead (actualLeaf I i pub H ρ σ b) u := by
  cases b with
  | output | exhausted => rfl
  | pending s q =>
    cases sel : packet I i pub (.pending s q) with
    | none => simp [rawTail,sel]
    | some t =>
      by_cases tie : t false = t true
      · have h := NativeReceiverStart.consume_equal I i pub H ρ σ s q t sel tie
        simp only [rawTail,sel,tie,↓reduceIte,actualLeaf,Result.restore,NativeCutMap.leafMap,NativeReplay.native]
        unfold NativeReceiverStart.original at h
        erw [h]
        rfl
      · have h := NativeReceiverStart.consume I i pub H ρ σ s q t sel tie
        simp only [rawTail,sel,tie,↓reduceIte,actualLeaf,Result.restore,NativeCutMap.leafMap,NativeReplay.native]
        unfold NativeReceiverStart.original at h
        erw [h]
        rfl

omit [∀ j, Fintype (Q j)] in
theorem rawTail_zero (b : Result Before) : tailAt b (0 : World Z A (R := R) i) = 0 := by
  rw [rawTail_eq]
  generalize actualLeaf I i pub H ρ σ b = e
  cases e with
  | output bit => cases bit <;> simp [NativeReplay.native]
  | exhausted => rfl
  | pending s q =>
    simp only [NativeReplay.native]
    split
    · split <;> simp
    · apply le_antisymm _ (accept_bounds ..).1
      exact (accept_bounds ..).2.trans (by simp)

theorem native_raw (v : World Z A (R := R) i) (unit : ‖v‖ = 1)
    (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
    (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j) :
    realScore {
      endpoint := Network.initial (ρ,σ)
      table := H
      envLeft := Z.activations.eval i
      sideLeft := A.activations.eval i} v =
    ∑ h : History (LocalUC.Bits W) cap, tailAt (seen h)
      (plain (NativeStage.readback D i addr 0
        ((pre p B D ports i fits Z A room j v unit pub).branch (D.tables i H) h))) := by
  let f := ReceiverBeforeFlight.native (RealP) ρ σ
  have startEq : HonestSimulation.cursorMap f ((Start).restore H) =
      ({endpoint := Network.initial (ρ,σ), table := H, envLeft := Z.activations.eval i,
        sideLeft := A.activations.eval i} : Cursor D.oracle i _) := by
    simp [f,NativeReceiverTwoKey.start,Snapshot.restore,HonestSimulation.cursorMap]
    exact ReceiverBeforeFlight.native_initial ρ σ
  rw [← startEq,← addressesPrefix_score (R := R) I i pub H Z A]
  have evaluated := NativeReceiverFlight.evaluate I i pub H ρ σ fits Z A room Start fullRead
    (fun b => by
      cases b with
      | output bit => cases bit <;> simp [NativeReplay.native]
      | exhausted => rfl
      | pending s q =>
        simp only [NativeReplay.native]
        split
        · split <;> simp
        · apply le_antisymm _ (accept_bounds ..).1
          exact (accept_bounds ..).2.trans (by simp)) v
  erw [evaluated]
  have cover : (Prog).within cap := run_within (R := R) (ReceiverBeforeFlight.endpoint I i pub)
    fits Z A _ room (halt I i pub) ((Start).rank+1) Start j zc ac
  have composed := NativeStage.evaluate D i idle addr 0 cap Prog H (memory v) cover
    (fun b u => tailAt b (plain u)) (fun b => by rw [map_zero,rawTail_zero])
  conv_lhs at composed => simp only [rawTail_eq]
  calc
    _ = _ := composed
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      unfold NativeReceiverHybrid.observed
      cases e : (state (Script.control idle) Prog h).result with
      | none => rfl
      | some b => rfl

end EchoOT.NativeReceiverLaw
