module

public import EchoOT.NativeReceiverFixed
public import EchoOT.NativeReceiverReplay
public import EchoOT.NativeStageFold
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature
import all EchoOT.NativeReceiverReplay
import all EchoOT.ReceiverSwitch
import all EchoOT.NativeReceiverFixed
import all EchoOT.NativeReceiverSegments

/-! The common-challenge continuation uses fresh payload coins independently
of the echo, the retained input, and the private quantum memory. -/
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

include post zc ac in
theorem terminal_value (π : Pack) (e : Hist × EchoValue) (l : Option (Hist × OfferValue))
    (out : PayloadNotice (Cipher (p.q i) (p.dim i) (p.message i) (p.packing i))) (v : Phys) :
    (view).finish Enc π e l out (prep v) =
      finalAt (match l with | none => readH (erun π) e.1 | some x => readH (orun π e) x.1) (notice out) v := by
  have cover : (trun π e l out).within cap := finish_within I i pub fits Z A room fuel j zc ac _ _
  rw [finish_score p B D ports i pub fits Z A room fuel cap post π e l out H v cover]
  have table : NativeOracleSchedule.native D i H = NativeReplaySignature.sessionTable D.oracle i H := by
    unfold NativeOracleSchedule.native NativeReplaySignature.sessionTable; rfl
  cases l <;> simp only [lastStage,finishAt,table]

include post σ zc ac in
theorem offer_value (π : Pack) (e : Hist × EchoValue) (t : Real.Branches (p.Keys i)) (b : Bool) (u : Phys) :
    (view).afterEcho pub step (Real.keys (Live) t) .common false false Enc π e (some b) (prep u) =
      ProofInterface.average CoinDraw fun y =>
        (orun π e).evaluate (NativeOracleSchedule.native D i H)
          (pay (Real.SenderTape.mk σ.challenge σ.challengeCoins σ.proofCoins y) fits Z A room ec sc t) u := by
  let : Fintype (((I).primitives i pub).Message) := inferInstanceAs (Fintype (PackedRegev.Bits (p.message i)))
  let key := Real.keys (Live) t
  let next (h : Hist) (l : OfferValue) (v : ψ) : ℝ :=
    match l with
    | none => (view).finish Enc π e (some (h,l)) .waiting v
    | some m => ProofInterface.average (pairLaw pub step key (p.packing i) false false m)
        fun c => (view).finish Enc π e (some (h,l)) (.sent c) v
  have unfoldScore : (view).afterEcho pub step (Real.keys (Live) t) .common false false Enc π e (some b) (prep u) =
      ∑ x : Hist × OfferValue, next x.1 x.2 (MeasuredQueries.branch Enc (prep u) ((view).offers π e) x) := by
    simp only [Replay.afterEcho]
    apply Finset.sum_congr rfl
    rintro ⟨h,l⟩ _
    cases l <;> simp only [next,replay,ReceiverSwitch.Missing.notice,ReceiverSwitch.payloadMessages,key]
    congr 1
  have empty (h : Hist) (l : OfferValue) : next h l 0 = 0 := by
    have z (o : PayloadNotice (Cipher (p.q i) (p.dim i) (p.message i) (p.packing i))) :
        (view).finish Enc π e (some (h,l)) o 0 = 0 := by
      have bds := (view).finish_bounds Enc π e (some (h,l)) o 0
      exact le_antisymm (bds.2.trans (by simp)) bds.1
    cases l with
    | none => exact z _
    | some m =>
      simp only [next]
      simp_rw [z]
      apply ProofInterface.average_const
  let fixed (y : paycoins) := pay (Real.SenderTape.mk σ.challenge σ.challengeCoins σ.proofCoins y) fits Z A room ec sc t
  have same (h : Hist) (r : Result Shadow) (hr : (state (Script.control idle) (orun π e) h).result = some r) (v : Phys) :
      next h (offer I i pub (some r)) (prep v) = ProofInterface.average CoinDraw (fun y => fixed y r v) := by
    have atH : readH (orun π e) h = r := by unfold historyResult; rw [hr]; rfl
    cases carried : offer I i pub (some r) with
    | none =>
      simp only [next,fixed, offerAt, carried,ProofInterface.average_const]
      exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π e (some (h,none)) .waiting v).trans
        (congrArg (fun r => finalAt r .wait v) atH)
    | some m =>
      simp only [next,fixed,offerAt,carried]
      erw [pairLaw_unmasked (u := p.message i) pub step key (p.packing i) false m,AdaptiveProof.average_map]
      congr 1
      funext y
      let c := fun b => PackedRegev.encrypt pub step (key b) (p.packing i) (m b) (y b)
      exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π e (some (h,some m)) (.sent c) v).trans
        (congrArg (fun r => finalAt r (.send c) v) atH)

  have folded := NativeStage.average_marked (L := OfferValue) D i idle addr 0 cap (orun π e)
    (untilOffer_within I i pub fits Z A room fuel j zc ac _) (fun h => (offer I i pub h : OfferValue)) H CoinDraw
    fixed (fun y => offer_zero I i pub H _ fits Z A room ec sc t) next empty same u
  exact unfoldScore.trans folded

end EchoOT.NativeReceiverReplay
