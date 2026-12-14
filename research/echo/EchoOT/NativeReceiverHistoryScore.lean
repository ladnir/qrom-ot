module

public import EchoOT.NativeReceiverFixed
public import EchoOT.NativeReceiverLaw
public import EchoOT.NativeReceiverSkip
import all EchoOT.NativeReceiverFixed
import all EchoOT.NativeReceiverLaw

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

/-! The native prefix dispatches its measured residual to the complete honest challenge/echo/offer continuation, or to the exact skip continuation. -/
public section
namespace EchoOT.NativeReceiverHistoryScore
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

noncomputable local instance : AddCommGroup ((I).K i) := (I).group i

local notation "Post" => NativeReceiverHybrid.post (R := R) p B D ports i fits Z A room j pub
local notation "fixed" => NativeReceiverFixed.echoAt I i pub H σ fits Z A room (Z.activations.eval i) (A.activations.eval i)

noncomputable def atHistory (h : History (LocalUC.Bits W) cap) (v : World Z A (R := R) i) : ℝ :=
  let finish := (method).accept Henc h none (NativeStage.prepare D i addr 0 (memory v))
  match flight h with
  | none => finish
  | some t =>
    if t false = t true then finish else
      let π := (Real.challengeCiphertexts (RealP) t σ, Real.proofFor (RealP) t σ)
      (NativeReceiverSegments.runFrom I i pub fits Z A room stageFuel true (Post h π)).evaluate
        (NativeReplaySignature.sessionTable D.oracle i H) (fixed t) (memory v)

include zc ac in
theorem fixed_history (h : History (LocalUC.Bits W) cap) (v : World Z A (R := R) i) :
    atHistory p B D ports i pub H σ fits Z A room j h v =
      NativeReceiverLaw.rawTail p B D ports i pub H ρ σ Z A (seen h) v := by
  cases sh : seen h with
  | output b =>
    have no : flight h = none := by unfold NativeReceiverHybrid.first; rw [sh]; rfl
    simp only [atHistory,no]
    rw [NativeReceiverSkip.score p B D ports i pub H fits Z A room j zc ac h (memory v)]
    unfold skipped
    erw [sh]
    cases b <;> simp [Script.evaluate,decision,NativeReceiverLaw.rawTail,environmentMemory_norm fits Z A room]
  | exhausted =>
    have no : flight h = none := by unfold NativeReceiverHybrid.first; rw [sh]; rfl
    simp only [atHistory,no]
    rw [NativeReceiverSkip.score p B D ports i pub H fits Z A room j zc ac h (memory v)]
    unfold skipped
    erw [sh]
    rfl
  | pending s q =>
    obtain ⟨present,ec,sc⟩ := NativeReceiverSkip.pending_valid p B D ports i pub fits Z A room j h s q sh
    obtain ⟨t,issued⟩ := Option.isSome_iff_exists.mp present
    have hit : flight h = some t := by unfold NativeReceiverHybrid.first; erw [sh]; exact issued
    by_cases tie : t false = t true
    · simp only [atHistory,hit,tie,↓reduceIte]
      rw [NativeReceiverLaw.rawTail_eq]
      exact NativeReceiverSkip.collision p B D ports i pub H ρ σ fits Z A room j zc ac h s q sh t hit tie v
    · simp only [atHistory,hit,tie,↓reduceIte,NativeReceiverLaw.rawTail,issued]
      unfold NativeReceiverHybrid.post
      erw [sh,hit]
      let advanced := NativeReceiverStart.post I i pub s t (Real.challengeCiphertexts (RealP) t σ) (Real.proofFor (RealP) t σ)
      exact NativeReceiverFixed.honest_post I i pub H ρ σ fits Z A room (Z.activations.eval i)
        (A.activations.eval i) advanced rfl ec ((Nat.sub_le _ _).trans sc) v

include zc ac in
theorem native_fixed (v : World Z A (R := R) i) (unit : ‖v‖ = 1) :
    realScore {
      endpoint := Network.initial (ρ,σ)
      table := H
      envLeft := Z.activations.eval i
      sideLeft := A.activations.eval i} v =
      ∑ h : History (LocalUC.Bits W) cap, atHistory p B D ports i pub H σ fits Z A room j h
        (plain (NativeStage.readback D i addr 0
          ((pre p B D ports i fits Z A room j v unit pub).branch (D.tables i H) h))) := by
  rw [NativeReceiverLaw.native_raw p B D ports i pub H ρ σ fits Z A room j v unit zc ac]
  apply Finset.sum_congr rfl
  intro h _
  exact (fixed_history p B D ports i pub H ρ σ fits Z A room j zc ac h _).symm

end EchoOT.NativeReceiverHistoryScore
