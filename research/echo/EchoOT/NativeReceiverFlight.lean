module

public import EchoOT.NativeReplayScheduler
public import EchoOT.ReceiverBeforeFlightNative
public import EchoOT.PackedNativePrefix
public import EchoOT.PackedInstance
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.ReceiverBeforeFlightNative

/-! The two-key search event at the first address flight of a corrupt native receiver. -/
public section
namespace EchoOT.NativeReceiverFlight
open LocalUC NativeReplay NativeReplayScheduler ReceiverBeforeFlight
open NativeCutMap NativeReplayActors HonestSimulation
open scoped Classical BigOperators

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
abbrev Short := ReceiverBeforeFlight.Short I i pub

def halt (s : Snapshot (Short I i pub)) (q : Request) :=
  ((decoded (endpoint I i pub) q).bind (cut s.endpoint)).isSome

def packet : Result (Short I i pub) → Option (Real.Branches (I.K i))
  | .pending s q => (decoded (endpoint I i pub) q).bind (cut s.endpoint)
  | _ => none

variable (G : O.Table i)
  (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))

def nativePacket : Leaf O i (RealState I i pub G) → Option (Real.Branches (I.K i))
  | .pending s q => deliveredAddresses I i pub G s q
  | _ => none

theorem packet_eq (result : Result (Short I i pub)) :
    packet I i pub result = nativePacket I i pub G
      (leafMap (ReceiverBeforeFlight.native ((I.routines i pub).bind G) ρ σ) (result.restore G)) := by
  cases result with
  | output | exhausted => rfl
  | pending s q =>
    cases q with
    | environment a =>
      cases a with
      | party j w => cases h : (I.partyInput i pub).decode w <;> simp [packet,decoded,endpoint,h,cut,nativePacket,leafMap,Result.restore,deliveredAddresses]
      | _ => rfl
    | side a =>
      cases a with
      | party j w => cases h : (I.partyInput i pub).decode w <;> simp [packet,decoded,endpoint,h,cut,nativePacket,leafMap,Result.restore,deliveredAddresses]
      | schedule w =>
        cases h : (I.realQuery i pub).decode w with
        | none => simp [packet,decoded,endpoint,h,nativePacket,leafMap,Result.restore,deliveredAddresses]
        | some req =>
          cases req with
          | deliverToSender =>
            cases ph : s.endpoint.phase <;> cases e : s.endpoint.incoming[s.endpoint.nextSender]? with
            | none =>
              simp [packet,decoded,endpoint,h,cut,issued,nativePacket,leafMap,Result.restore,Snapshot.restore,deliveredAddresses,cursorMap,ReceiverBeforeFlight.native,ph,e]
              all_goals try erw [e]
              all_goals rfl
            | some x => cases x <;> simp [packet,decoded,endpoint,h,cut,issued,nativePacket,leafMap,Result.restore,Snapshot.restore,deliveredAddresses,cursorMap,ReceiverBeforeFlight.native,ph,e] <;> erw [e] <;> rfl
          | _ => simp [packet,decoded,endpoint,h,cut,nativePacket,leafMap,Result.restore,deliveredAddresses]
      | _ => rfl

variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : O.addressWidth i + O.answerWidth i ≤ W) (Z A : Controller O)
  (room : Room Z A i W) (s : Snapshot (Short I i pub))

noncomputable def script := NativeReplayScheduler.run (R := R) (endpoint I i pub) fits Z A
  (I.publicWord i {1} pub) room (halt I i pub) (s.rank+1) s

theorem score (weight : Option (Real.Branches (I.K i)) → ℝ) (v : World Z A (R := R) i) :
    (addressesPrefix (R := R) I i pub G Z A (cursorMap (ReceiverBeforeFlight.native ((I.routines i pub).bind G) ρ σ) (s.restore G))).score
      (fun b u => weight (nativePacket I i pub G b) * ‖u‖ ^ 2) v =
    (script (R := R) I i pub fits Z A room s).evaluate (NativeReplaySignature.sessionTable O i G)
      (fun b u => weight (packet I i pub b) * ‖u‖ ^ 2)
      (environmentMemory fits Z A room.zMemory room.aMemory v) := by
  erw [addressesPrefix_eq (R := R) I i pub G ρ σ Z A (s.restore G), score_map]
  apply Eq.symm
  apply run_evaluate (endpoint I i pub) fits Z A _ room G rfl (halt I i pub) (s.rank+1) s
    (fun b u => weight (packet I i pub b) * ‖u‖ ^ 2) (by simp)
  intro b u
  rw [packet_eq I i pub G ρ σ b, environmentMemory_norm fits Z A room]
  rfl

end EchoOT.NativeReceiverFlight
