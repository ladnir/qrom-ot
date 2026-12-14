module

public import EchoOT.NativeReceiverGenuineHistory
public import EchoOT.NativeExperimentLaw
import all EchoOT.NativeExperimentLaw
import all EchoOT.HonestSimulationPacked
public import EchoOT.HonestSimulationPacked
public import EchoOT.NativeReceiverProofRead
public import EchoOT.NativeReceiverCommonScore
import all EchoOT.NativeReceiverHistoryScore
import all EchoOT.NativeReceiverReplay
import all EchoOT.NativeReceiverCommonScore
import all EchoOT.PackedNativePrefix

public import EchoOT.NativeReceiverHistoryScore
import all EchoOT.NativeSchedulerMemory
import all EchoOT.ProofDomains
import all EchoOT.PackedInstance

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
namespace EchoOT.NativeReceiverGenuine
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

local notation "mrStep" => PackedRegev.scale (p.q i) (p.packing i)
local notation "witness" => (σ.challenge,σ.challengeCoins)
local notation "payloadDraw" => Cslib.Probability.PMF.uniformOfFintype
  (Real.Branches (ReceiverSwitch.Coins (p.rows i) (p.message i) (p.packing i)))
variable (v : World Z A (R := R) i) (unit : ‖v‖ = 1)
local notation "prefixNow" => pre p B D ports i fits Z A room j v unit pub
local notation "view" => replayAt (R := R) p B D ports i fits Z A room j pub
local notation "posState" => fun h => plain (NativeStage.readback D i addr 0 (ProofInterface.Prefix.branch prefixNow (D.tables i H) h))

include zc ac in
theorem redraw_fixed :
    (ProofInterface.average payloadDraw fun y =>
      NativeExperimentLaw.fixed I i {1} Z A v pub H (ρ,{σ with messageCoins := y})) =
      ∑ h : History (LocalUC.Bits W) cap,
        AdaptiveProof.onHistory (ReceiverSwitch.adaptiveTest prefixNow flight view method pub mrStep witness)
          (fun st wit => (B.proofSystem i pub).prove st wit σ.proofCoins) (D.tables i H) h := by
  calc
    _ = ProofInterface.average payloadDraw (fun y => ∑ h : History (LocalUC.Bits W) cap,
        NativeReceiverHistoryScore.atHistory p B D ports i pub H {σ with messageCoins := y}
          fits Z A room j h (posState h)) := by
      apply congrArg (ProofInterface.average payloadDraw)
      funext y
      exact NativeReceiverHistoryScore.native_fixed p B D ports i pub H ρ {σ with messageCoins := y}
        fits Z A room j zc ac v unit
    _ = _ := by
      rw [AdaptiveProof.average_sum]
      apply Finset.sum_congr rfl
      intro h _
      exact (genuine_at p B D ports i pub H σ fits Z A room j zc ac v unit h).symm

end EchoOT.NativeReceiverGenuine
