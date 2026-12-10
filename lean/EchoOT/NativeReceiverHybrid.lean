module

public import EchoOT.NativeReceiverReplay
public import EchoOT.NativeReceiverTwoKey
public import EchoOT.NativeReceiverStart
public import EchoOT.NativeReceiverFlightFold
public import EchoOT.ReceiverBound
import all EchoOT.NativeReceiverFlight
import all EchoOT.NativeReceiverTwoKey
import all EchoOT.NativeReplayScheduler

/-! The receiver hybrid instantiated with the packed protocol's native
controllers, queued address delivery, posted confirmation and final decision. -/
public section
namespace EchoOT.NativeReceiverHybrid
open LocalUC PackedInstance NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline
open NativeReplayFlatten ReceiverSwitch
open scoped BigOperators Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
local notation "I" => instanceAt p B D ports
variable (i : ℕ) {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z A : Controller D.oracle) {R : Type} [Fintype R] (room : Room Z A i W) (j : ℕ)
  (v : World Z A (R := R) i) (unit : ‖v‖ = 1)
local notation "idle" => (fun _ : Fin W => false)
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)
local notation "cap" => NativeReceiverTwoKey.layers p D i Z A j
local notation "Start" => NativeReceiverTwoKey.start p B D ports i Z A
local notation "Hist" => History (LocalUC.Bits W) cap
local notation "Program" => NativeReceiverFlight.script (R := R) I i
local notation "memory" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "packet" => ReceiverSwitch.Packet (p.q i) (p.dim i) (p.challenge i) (p.packing i) (Proof i)
local notation "space" => NativeStage.WorkSpace D i (NativeReceiverReplay.Workspace (R := R) p D i fits)
local notation "stageFuel" => (2 * Z.activations.eval i + A.activations.eval i + 2)
local notation "stageCap" => (stageFuel * (j+4))

noncomputable def pre (pub : p.Matrix i) :=
  PackedNativePrefix.toPrefix D i idle addr 0 cap (Program pub fits Z A room (Start pub)) (memory v)
    ((environmentMemory_norm fits Z A room v).trans unit)

noncomputable def observed (pub : p.Matrix i) (h : Hist) :=
  ((state (Script.control idle) (Program pub fits Z A room (Start pub)) h).result).getD Result.exhausted

local notation "seen" => observed (R := R) p B D ports i fits Z A room j

noncomputable def first (pub : p.Matrix i) (h : Hist) :=
  NativeReceiverFlight.packet I i pub (seen pub h)

local notation "flight" => first (R := R) p B D ports i fits Z A room j

noncomputable def post (pub : p.Matrix i) (h : Hist) (π : packet) :=
  let s := match seen pub h with | .pending s _ => s | _ => Start pub
  let t := (flight pub h).getD (fun _ => (0 : p.Keys i))
  NativeReceiverStart.post I i pub s t π.1 π.2

noncomputable def replayAt (pub : p.Matrix i) (h : Hist) :=
  NativeReceiverReplay.replay (R := R) p B D ports i pub fits Z A room stageFuel stageCap
    (post (R := R) p B D ports i fits Z A room j pub h)

noncomputable def skipped (pub : p.Matrix i) (h : Hist) :
    NativeReplayScheduler.Flow (T := ReceiverAfterChallenge.Short I i pub) (R := R) fits :=
  match seen pub h with
  | .pending s _ => NativeReceiverSegments.runFrom I i pub fits Z A room stageFuel true
      (NativeReceiverStart.aborted I i pub s ((flight pub h).getD (fun _ => (0 : p.Keys i))))
  | .output b => .terminal (.output b)
  | .exhausted => .terminal .exhausted

def decision {T : Type} : Option (Result T) → Bool
  | some (.output b) => b
  | _ => false

noncomputable def noProof (pub : p.Matrix i) : ProofInterface.Continuation (p.Keys i) (Q i) space Hist
    (History (LocalUC.Bits W) stageCap × Bool) (Statement (p.q i) (p.rows i) (p.dim i) (p.challenge i) (p.packing i))
    (Proof i) (D i).answerWidth where
  schedule h _ := NativeStage.marked D i idle addr 0 stageCap (skipped (R := R) p B D ports i fits Z A room j pub h) decision
  accepts _ _ t := if t.2 then Finset.univ else ∅

local notation "preFor" => pre p B D ports i fits Z A room j v unit
local notation "rFor" => replayAt (R := R) p B D ports i fits Z A room j
local notation "noSecond" => noProof (R := R) p B D ports i fits Z A room j
local notation "step" => PackedRegev.scale (p.q i) (p.packing i)

variable [Fintype (PC i)] [Fintype (SC i)]

theorem common_to_split (security : ℕ) {εzk : ℝ}
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i)
    (tests : (pub : p.Matrix i) → AdaptiveProof.Admissible (p.Keys i) (Q i) (V i)
      (Statement (p.q i) (p.rows i) (p.dim i) (p.challenge i) (p.packing i))
      (PackedWitness (p.rows i) (p.challenge i) (p.packing i)) (Proof i) (D i).answerWidth (packedRelation pub step))
    (zk : ∀ pub, AdaptiveProof.ZeroKnowledge (packedRelation pub step) (B.proofSystem i pub) (tests pub) εzk)
    (admitted : ∀ pub w, (tests pub).allows
      (adaptiveTest (preFor pub) (flight pub) (rFor pub) (noSecond pub) pub step w)) :
    |honestScore (B.proofSystem i) preFor flight rFor noSecond step -
      acceptScore (B.proofSystem i) preFor flight rFor noSecond step ((2 : ℚ)^security)⁻¹ .split| ≤
      εzk + (2 * (cap : ℝ) + 1)^4 / 2^(4*security+2) +
        switchCost (p.challenge i) (p.message i) (p.packing i) ((2 : ℚ)^security)⁻¹ :=
  ReceiverBound.honest_to_split preFor flight (B.proofSystem i) rFor noSecond step security cap dimension
    (fun pub => (PackedNativePrefix.queries D i idle addr 0 cap (Program pub fits Z A room (Start pub)) (memory v)
      ((environmentMemory_norm fits Z A room v).trans unit)).le) tests zk admitted

end EchoOT.NativeReceiverHybrid
