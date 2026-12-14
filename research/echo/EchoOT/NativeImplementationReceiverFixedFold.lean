module

public import EchoOT.NativeImplementationReceiverAverages
public import EchoOT.NativeImplementationReceiverSplitStages
public import EchoOT.NativeReceiverCommon
import all EchoOT.NativeReceiverCommon
import all EchoOT.NativeReceiverReplay
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeImplementationReceiverSplitStages
import all EchoOT.NativeImplementationReceiverReplay
import all EchoOT.NativeStage
import all EchoOT.NativeReplaySignature

/-! A fixed tape through the padded echo and offer schedules. The proof
uses one physical script evaluation at each measured boundary. -/

public section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace EchoOT.NativeImplementation.Receiver

open LocalUC PackedInstance ReceiverAfterChallenge NativeReplayActors NativeReplayScheduler NativeReplayTimeline
open NativeReplayFlatten NativeReceiverSegments NativeReceiverFixed NativeReceiverReplay ReceiverSwitch
open scoped BigOperators Classical
attribute [local instance] Parameters.prime

section Marked

variable {K Q V Pad : ℕ → Type}
  [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] [∀ j, Fintype (Q j)]
  [∀ j, DecidableEq (K j)] [∀ j, DecidableEq (Q j)]
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (D : ProofDomains.Family K Q V Pad) (i : ℕ) {Z X B L : Type}
  [Fintype Z] [Fintype X] [Fintype L] [DecidableEq L]
  (idle : X) (a : D.oracle.Address i) (k : K i) (cap : ℕ)
  (s : Script (D.oracle.Address i) Z X (D i).answerWidth B) (covers : s.within cap)
  (classify : Option B → L) (H : D.oracle.Table i)

include covers in
private theorem fixed_marked (f : B → NativeStage.Physical D i Z → ℝ) (fz : ∀ b, f b 0 = 0)
    (read : History X cap → L → NativeStage.State D i Z → ℝ) (rz : ∀ h l, read h l 0 = 0)
    (same : ∀ h b, (state (Script.control idle) s h).result = some b → ∀ v,
      read h (classify (some b)) (NativeStage.prepare D i a k v) = f b v)
    (v : NativeStage.Physical D i Z) :
    (∑ r : History X cap × L, read r.1 r.2
      (MeasuredQueries.branch (ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i)
        (NativeOracleSchedule.proof D i)) (NativeStage.prepare D i a k v)
        (NativeStage.marked D i idle a k cap s classify) r)) =
    s.evaluate (NativeOracleSchedule.native D i H) f v := by
  rw [NativeStage.sum_marked D i idle a k cap s classify H v read rz]
  rw [Script.schedule_evaluate idle _ s cap covers f fz v]
  apply Finset.sum_congr rfl
  intro h _
  obtain ⟨b,hb⟩ := Script.result_some s idle cap covers h
  simpa only [NativeStage.tag,hb,Option.map_some,Option.getD_some] using
    same h b hb (residual (Script.control idle) s (NativeOracleSchedule.native D i H) v h)

end Marked

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
  (i : ℕ) (pub : p.Matrix i) (H : D.oracle.Table i)
  (ρ : ReceiverMachine.Tape (primitives p B i pub) (SC i))
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z A : Controller D.oracle) (room : Room Z A i W) (ec sc j : ℕ)
local notation "I" => instanceAt p B D ports
local notation "Prim" => primitives p B i pub
local notation "fuel" => (2*ec+sc+2)
local notation "cap" => ((2*ec+sc+2)*(j+4))
local notation "Hist" => History (LocalUC.Bits W) cap
local notation "Shadow" => Short I i pub
local notation "Pack" => Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i)
local notation "EchoValue" => Option (PackedRegev.Bits (p.challenge i))
local notation "OfferValue" => Option (Real.Branches (PackedRegev.Bits (p.message i)))
local notation "d" => PackedRegev.scale (p.q i) (p.packing i)
local notation "Phys" => NativeStage.Physical D i (Workspace (R := R) p D i fits)
local notation "Space" => NativeStage.State D i (Workspace (R := R) p D i fits)
local notation "idle" => (fun _ : Fin W => false)
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)
local notation "prep" => NativeStage.prepare D i addr 0
local notation "Enc" => ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
local notation "NativeG" => NativeOracleSchedule.native D i H
local notation "finalAt" => NativeReceiverFixed.finishAt I i pub H fits Z A room ec sc
local notation "FixedOffer" => fixedOffer (R := R) I i pub H ρ (fun _ => false)

variable (post : Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i) →
  Snapshot (Short (instanceAt p B D ports) i pub))
local notation "view" => NativeReceiverReplay.replay (R := R) p B D ports i pub fits Z A room fuel cap post
local notation "orun" => offerStage (R := R) p B D ports i pub fits Z A room fuel cap post
local notation "erun" => echoStage (R := R) p B D ports i pub fits Z A room fuel post
local notation "readH" => historyResult (R := R) p B D ports i pub fits cap

variable (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)

include zc ac in
theorem fixed_offer_fold (π : Pack) (e : Hist × EchoValue) (key : Real.Branches (p.Keys i))
    (b : Bool) (u : Phys) :
    afterEchoFixed (view) pub d key Enc π e (some b) ρ.payloadCoins (prep u) =
      (orun π e).evaluate NativeG (FixedOffer key fits Z A room ec sc b) u := by
  let : Fintype ((I).primitives i pub).Message := inferInstanceAs (Fintype (PackedRegev.Bits (p.message i)))
  let next (log : Hist) (l : OfferValue) (v : Space) : ℝ :=
    match l with
    | none => (view).finish Enc π e (some (log,l)) .waiting v
    | some m => (view).finish Enc π e (some (log,l)) (.sent (splitCipher Prim ρ (fun _ => false) key b m)) v
  have codec (m : Real.Branches (PackedRegev.Bits (p.message i))) :
      (fun j => PackedRegev.encrypt pub d (key j) (p.packing i)
        (payloadMessages .split b 0 m j) (ρ.payloadCoins j)) = splitCipher Prim ρ (fun _ => false) key b m := rfl
  have expand : afterEchoFixed (view) pub d key Enc π e (some b) ρ.payloadCoins (prep u) =
      ∑ x : Hist × OfferValue, next x.1 x.2 (MeasuredQueries.branch Enc (prep u) ((view).offers π e) x) := by
    simp only [afterEchoFixed]
    apply Finset.sum_congr rfl
    rintro ⟨log,l⟩ _
    cases l with
    | none => rfl
    | some m => simp only [NativeReceiverReplay.replay,next,codec]
  have zero (log : Hist) (l : OfferValue) : next log l 0 = 0 := by
    cases l with
    | none => exact replay_finish_zero (view) Enc π e (some (log,none)) .waiting
    | some m =>
      exact replay_finish_zero (view) Enc π e (some (log,some m))
        (.sent (splitCipher Prim ρ (fun _ => false) key b m))
  have pointwise (log : Hist) (r : Result Shadow) (hr : (state (Script.control idle) (orun π e) log).result = some r)
      (v : Phys) : next log (offer I i pub (some r)) (prep v) = FixedOffer key fits Z A room ec sc b r v := by
    have done : readH (orun π e) log = r := by unfold historyResult; rw [hr]; rfl
    cases carried : offer I i pub (some r) with
    | none =>
      simp only [next,fixedOffer,carried]
      exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π e (some (log,none)) .waiting v).trans
        (congrArg (fun r => finalAt r .wait v) done)
    | some messages =>
      let cipher := splitCipher Prim ρ (fun _ => false) key b messages
      simp only [next,fixedOffer,carried]
      exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π e (some (log,some messages)) (.sent cipher) v).trans
        (congrArg (fun r => finalAt r (.send cipher) v) done)
  have offers : (view).offers π e = NativeStage.marked (L := OfferValue)
      D i idle addr 0 cap (orun π e) (fun x => (offer I i pub x : OfferValue)) := by
    unfold NativeReceiverReplay.replay
    rfl
  rw [expand,offers]
  exact fixed_marked (L := OfferValue) D i idle addr 0 cap (orun π e)
    (untilOffer_within I i pub fits Z A room fuel j zc ac _) (fun x => (offer I i pub x : OfferValue)) H
    (FixedOffer key fits Z A room ec sc b) (fixedOffer_zero I i pub H ρ _ key fits Z A room ec sc b)
    next zero pointwise u

include zc ac in
theorem fixed_echo_fold (π : Pack) (key : Real.Branches (p.Keys i)) (u : Phys) :
    (∑ x : Hist × EchoValue, afterEchoFixed (view) pub d key Enc π x
      (x.2.bind (SplitEcho.extract (ρ.echoes false) (ρ.echoes true))) ρ.payloadCoins
      (MeasuredQueries.branch Enc (prep u) ((view).echoes π) x)) =
      (erun π).evaluate NativeG (fixedEcho (R := R) I i pub H ρ (fun _ => false) key fits Z A room ec sc) u := by
  let : Fintype ((I).primitives i pub).Challenge := inferInstanceAs (Fintype (PackedRegev.Bits (p.challenge i)))
  let fixed := fixedEcho (R := R) I i pub H ρ (fun _ => false) key fits Z A room ec sc
  let next (log : Hist) (e : EchoValue) (v : Space) := afterEchoFixed (view) pub d key Enc π (log,e)
    (e.bind (SplitEcho.extract (ρ.echoes false) (ρ.echoes true))) ρ.payloadCoins v
  have zero (log : Hist) (e : EchoValue) : next log e 0 = 0 := by
    apply afterEchoFixed_zero
  have encodeTable : NativeG = NativeReplaySignature.sessionTable D.oracle i H := rfl
  have pointwise (log : Hist) (r : Result Shadow) (hr : (state (Script.control idle) (erun π) log).result = some r)
      (v : Phys) : next log (echo I i pub (some r)) (prep v) = fixed r v := by
    have done : readH (erun π) log = r := by unfold historyResult; rw [hr]; rfl
    cases e : echo I i pub (some r) with
    | none =>
      simp only [next,afterEchoFixed,Replay.failedEchoNotice,NativeReceiverReplay.replay,Missing.notice,fixed,fixedEcho,e]
      exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π (log,none) none .waiting v).trans
        (congrArg (fun r => finalAt r .wait v) done)
    | some sample =>
      let x : PackedRegev.Bits (p.challenge i) := sample
      let f : PackedRegev.Bits (p.challenge i) → Option Bool := SplitEcho.extract (ρ.echoes false) (ρ.echoes true)
      have eqNative : @SplitEcho.extract _ ((I).eqChallenge i pub) (ρ.echoes false) (ρ.echoes true) sample = f x := by
        exact congrArg (fun dec : DecidableEq (PackedRegev.Bits (p.challenge i)) =>
          @SplitEcho.extract _ dec (ρ.echoes false) (ρ.echoes true) x) (Subsingleton.elim _ _)
      cases found : f x with
      | none =>
        simp only [next,e,fixed,fixedEcho]
        have known : (some x).bind f = none := found
        erw [known,eqNative,found]
        exact (terminal_value p B D ports i pub H fits Z A room ec sc j post zc ac π (log,some sample) none .abort v).trans
          (congrArg (fun r => finalAt r .abort v) done)
      | some b =>
        simp only [next,e,fixed,fixedEcho]
        have known : (some x).bind f = some b := found
        erw [known,eqNative,found,fixed_offer_fold p B D ports i pub H ρ fits Z A room ec sc j post zc ac π (log,some sample) key b v]
        erw [offerStage,done,encodeTable]
  exact fixed_marked (L := EchoValue) D i idle addr 0 cap (erun π)
    (runFrom_within I i pub fits Z A room fuel j zc ac true (post π)) (fun x => (echo I i pub x : EchoValue)) H
    fixed (fixedEcho_zero I i pub H ρ _ key fits Z A room ec sc) next zero pointwise u

end EchoOT.NativeImplementation.Receiver
