module

public import EchoOT.NativeReceiverSegments
public import EchoOT.PackedInstance
public import EchoOT.ReceiverAdaptive
import all EchoOT.NativeStage
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReplayScheduler

/-! The concrete echo, offer and terminal schedules used in the packed
receiver hybrid. Their history contains the public command measurements, a
copy of the delayed echo or offer, and the final environment decision. -/
public section
namespace EchoOT.NativeReceiverReplay
open NativeReceiverSegments NativeReplayScheduler NativeReplayActors NativeReplayTimeline NativeReplayFlatten
open PackedInstance LocalUC ReceiverAfterChallenge
open scoped BigOperators Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
local notation "I" => instanceAt p B D ports
variable (i : ℕ) (pub : p.Matrix i) {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z A : Controller D.oracle) {R : Type} [Fintype R] (room : Room Z A i W) (fuel cap : ℕ)
local notation "Shadow" => Short I i pub
local notation "Packet" => ReceiverSwitch.Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i)
abbrev Workspace := NativeReplaySignature.CommonWork D.oracle i fits (Ref W R)
local notation "EchoValue" => Option (PackedRegev.Bits (p.challenge i))
local notation "OfferValue" => Option (Real.Branches (PackedRegev.Bits (p.message i)))
local notation "Hist" => History (LocalUC.Bits W) cap
variable (post : ReceiverSwitch.Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i) →
  Snapshot (Short (instanceAt p B D ports) i pub))
local notation "idle" => (fun _ : Fin W => false)
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)

noncomputable def echoStage (π : Packet) :=
  runFrom (R := R) I i pub fits Z A room fuel true (post π)

noncomputable def historyResult (s : Flow (T := Shadow) (R := R) fits) (h : Hist) :=
  ((state (Script.control idle) s h).result).getD Result.exhausted

local notation "eStage" => echoStage (R := R) p B D ports i pub fits Z A room fuel post
local notation "readH" => historyResult (R := R) p B D ports i pub fits cap

noncomputable def offerStage (π : Packet) (e : Hist × EchoValue) :=
  untilOffer (R := R) I i pub fits Z A room fuel (readH (eStage π) e.1)

local notation "oStage" => offerStage (R := R) p B D ports i pub fits Z A room fuel cap post

def notice {MC : Type} : ReceiverSwitch.PayloadNotice MC → Notice MC
  | .abort => .abort
  | .waiting => .wait
  | .sent c => .send c

noncomputable def lastStage (π : Packet) (e : Hist × EchoValue) (l : Option (Hist × OfferValue))
    (out : ReceiverSwitch.PayloadNotice (ReceiverSwitch.Cipher (p.q i) (p.dim i) (p.message i) (p.packing i))) :=
  let current := match l with
    | none => readH (eStage π) e.1
    | some l => readH (oStage π e) l.1
  finish (R := R) I i pub fits Z A room fuel current (notice out)

local notation "tStage" => lastStage (R := R) p B D ports i pub fits Z A room fuel cap post

/-- An admitted adaptive proof test can execute these same stages for either proof packet. -/
noncomputable def replay : ReceiverSwitch.EchoReplay (p.q i) (p.rows i) (p.dim i)
    (p.challenge i) (p.message i) (p.packing i) (D i).answerWidth (Q i)
    (NativeStage.WorkSpace D i (Workspace (R := R) p D i fits))
    (Hist × EchoValue) (Hist × OfferValue) (Hist × Bool) (Proof i) where
  echoes π := NativeStage.marked D i idle addr 0 cap (eStage π) (echo I i pub)
  echo e := e.2
  missingEcho _ := .idle
  offers π e := NativeStage.marked D i idle addr 0 cap (oStage π e) (offer I i pub)
  offer l := l.2
  missingOffer _ := .idle
  suffix π e l out := NativeStage.marked D i idle addr 0 cap (tStage π e l out) (decision I i pub)
  accepts _ _ _ _ t := if t.2 then Finset.univ else ∅

local notation "view" => replay (R := R) p B D ports i pub fits Z A room fuel cap post

theorem query_counts (π : Packet) (e : Hist × EchoValue) (l : Option (Hist × OfferValue))
    (out : ReceiverSwitch.PayloadNotice (ReceiverSwitch.Cipher (p.q i) (p.dim i) (p.message i) (p.packing i))) :
    MeasuredQueries.queries ((view).echoes π) = cap ∧
    MeasuredQueries.queries ((view).offers π e) = cap ∧
    MeasuredQueries.queries ((view).suffix π e l out) = cap :=
  ⟨NativeStage.marked_queries .., NativeStage.marked_queries .., NativeStage.marked_queries ..⟩

/-- After virtual publication or abort, the replay's final basis test is the
decision of the actual scheduled environment. -/
theorem finish_score (π : Packet) (e : Hist × EchoValue) (l : Option (Hist × OfferValue))
    (out : ReceiverSwitch.PayloadNotice (ReceiverSwitch.Cipher (p.q i) (p.dim i) (p.message i) (p.packing i)))
    (H : D.oracle.Table i) (u : NativeStage.Physical D i (Workspace (R := R) p D i fits))
    (covers : (tStage π e l out).within cap) :
    (view).finish (ProofInterface.Tables.encode (D.tables i H)
      (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) π e l out
        (NativeStage.prepare D i addr 0 u) =
      (tStage π e l out).evaluate (NativeOracleSchedule.native D i H) (fun b v =>
        if decision I i pub (some b) then ‖v‖ ^ 2 else 0) u := by
  let bit (b : Result Shadow) := decision I i pub (some b)
  have eq : decision I i pub = fun x => (x.map bit).getD false := by
    funext x
    cases x <;> rfl
  change (∑ t, Cslib.Quantum.measureProb (MeasuredQueries.branch _ _ (NativeStage.marked D i idle addr 0 cap
    (tStage π e l out) (decision I i pub)) t) (if t.2 then Finset.univ else ∅)) = _
  rw [eq]
  exact NativeStage.accept_marked D i idle addr 0 cap _ H u covers bit

end EchoOT.NativeReceiverReplay
