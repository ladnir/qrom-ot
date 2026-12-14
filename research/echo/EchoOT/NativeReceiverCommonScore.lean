module

public import EchoOT.NativeReceiverCommon
import all EchoOT.ReceiverAdaptive

public import EchoOT.NativeReceiverFixed
public import EchoOT.NativeReceiverReplay
public import EchoOT.NativeStageFold
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature
import all EchoOT.NativeReceiverReplay
import all EchoOT.ReceiverSwitch
import all EchoOT.NativeReceiverFixed
import all EchoOT.NativeReceiverSegments

/-! Replay of the genuine challenge, measured echo, payload and terminal observation. -/
public section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
namespace EchoOT.NativeReceiverReplay
open LocalUC PackedInstance ReceiverAfterChallenge NativeReplayActors NativeReplayScheduler NativeReplayTimeline
open NativeReplayFlatten NativeReceiverSegments NativeReceiverFixed ReceiverSwitch
open scoped BigOperators Classical
attribute [local instance] Parameters.prime
variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
local notation "I" => instanceAt p B D ports
variable (i : ℕ) (pub : p.Matrix i) (H : D.oracle.Table i)
local notation "Live" => OracleRoutines.bind (Instance.routines I i pub) H
noncomputable local instance : AddCommGroup ((I).K i) := (I).group i
variable (σ : Real.SenderTape (((instanceAt p B D ports).routines i pub).bind H)) {W : ℕ} {R : Type} [Fintype R]
  (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W) (Z A : Controller D.oracle)
  (room : Room Z A i W) (ec sc j : ℕ)
local notation "fuel" => 2*ec+sc+2
local notation "cap" => ((2*ec+sc+2)*(j+4))
local notation "Hist" => History (LocalUC.Bits W) cap
local notation "Shadow" => Short I i pub
local notation "Pack" => Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i)
variable (post : Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i) →
  Snapshot (Short (instanceAt p B D ports) i pub))
local notation "idle" => (fun _ : Fin W => false)
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)
local notation "view" => replay (R := R) p B D ports i pub fits Z A room fuel cap post
local notation "erun" => echoStage (R := R) p B D ports i pub fits Z A room fuel post
local notation "orun" => offerStage (R := R) p B D ports i pub fits Z A room fuel cap post
local notation "trun" => lastStage (R := R) p B D ports i pub fits Z A room fuel cap post
local notation "readH" => historyResult (R := R) p B D ports i pub fits cap
local notation "Phys" => NativeStage.Physical D i (Workspace (R := R) p D i fits)
local notation "ψ" => NativeStage.State D i (Workspace (R := R) p D i fits)
local notation "Enc" => ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
local notation "paycoins" => Real.Branches (Coins (p.rows i) (p.message i) (p.packing i))
local notation "step" => PackedRegev.scale (p.q i) (p.packing i)
local notation "pay" => NativeReceiverFixed.offerAt (R := R) I i pub H
local notation "finalAt" => NativeReceiverFixed.finishAt I i pub H fits Z A room ec sc
local notation "prep" => NativeStage.prepare D i addr 0
local notation "CoinDraw" => Cslib.Probability.PMF.uniformOfFintype paycoins
variable (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)
local notation "EchoValue" => Option (PackedRegev.Bits (p.challenge i))
local notation "OfferValue" => Option (Real.Branches (PackedRegev.Bits (p.message i)))

include post σ zc ac in
theorem common_value (π : Pack) (t : Real.Branches (p.Keys i)) (u : Phys) :
    ((view).commonTail pub step (Real.keys (Live) t) π σ.challenge).score Enc (prep u) =
      ProofInterface.average CoinDraw fun y =>
        (erun π).evaluate (NativeOracleSchedule.native D i H)
          (NativeReceiverFixed.echoAt (R := R) I i pub H {σ with messageCoins := y} fits Z A room ec sc t) u := by
  let key : Real.Branches (p.Keys i) := Real.keys (Live) t
  let fixed (y : paycoins) := NativeReceiverFixed.echoAt (R := R) I i pub H
    {σ with messageCoins := y} fits Z A room ec sc t
  let next (h : Hist) (x : EchoValue) (v : ψ) :=
    (view).afterEcho pub step key .common false false Enc π (h,x)
      (echoChoice (X := PackedRegev.Bits (p.challenge i)) .common false σ.challenge σ.challenge x) v
  have empty (h : Hist) (x : EchoValue) : next h x 0 = 0 := by
    have bounds := (view).afterEcho_bounds pub step key .common false false Enc π (h,x)
      (echoChoice (X := PackedRegev.Bits (p.challenge i)) .common false σ.challenge σ.challenge x) 0
    exact le_antisymm (bounds.2.trans (by simp)) bounds.1
  have same (h : Hist) (r : Result Shadow) (hr : (state (Script.control idle) (erun π) h).result = some r) (v : Phys) :
      next h (echo I i pub (some r)) (prep v) = ProofInterface.average CoinDraw (fun y => fixed y r v) := by
    have atH : readH (erun π) h = r := by unfold historyResult; rw [hr]; rfl
    cases hx : echo I i pub (some r) with
    | none =>
      simp only [next,echoChoice,Replay.afterEcho,Replay.failedEchoNotice,replay,Missing.notice,fixed,echoAt,hx,
        ProofInterface.average_const]
      exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π (h,none) none .waiting v).trans
        (congrArg (fun r => finalAt r .wait v) atH)
    | some x =>
      by_cases hit : x = σ.challenge
      · have good : echoChoice (X := PackedRegev.Bits (p.challenge i)) .common false σ.challenge σ.challenge (some x) = some true := by
          simp only [echoChoice]; split_ifs <;> first | rfl | contradiction
        unfold next
        erw [good]
        erw [offer_value p B D ports i pub H σ fits Z A room ec sc j post zc ac π (h,some x) t true v]
        apply congrArg (ProofInterface.average CoinDraw)
        funext y
        have table : NativeOracleSchedule.native D i H = NativeReplaySignature.sessionTable D.oracle i H := by
          unfold NativeOracleSchedule.native NativeReplaySignature.sessionTable; rfl
        simp only [fixed,echoAt,hx,offerStage,atH,table]
        split_ifs; rfl
      · have bad : echoChoice (X := PackedRegev.Bits (p.challenge i)) .common false σ.challenge σ.challenge (some x) = none := by
          simp only [echoChoice]; split_ifs <;> first | rfl | contradiction
        unfold next
        erw [bad]
        simp only [Replay.afterEcho,Replay.failedEchoNotice,replay,fixed,echoAt,hx]
        split_ifs
        rw [ProofInterface.average_const]
        exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π (h,some x) none .abort v).trans
          (congrArg (fun r => finalAt r .abort v) atH)
  have folded := NativeStage.average_marked (L := EchoValue) D i idle addr 0 cap (erun π)
    (runFrom_within I i pub fits Z A room fuel j zc ac true (post π)) (fun h => (echo I i pub h : EchoValue)) H CoinDraw
    fixed (fun y => echo_zero I i pub H _ fits Z A room ec sc t) next empty same u
  rw [Replay.commonTail_score (view) pub step _ π σ.challenge σ.challenge Enc (prep u)]
  exact folded

end EchoOT.NativeReceiverReplay
