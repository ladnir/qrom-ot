module

public import EchoOT.NativeSenderExtractionTerminal
public import EchoOT.NativeSenderReceiptInvariant
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptInvariant
import all EchoOT.NativeReplayScheduler
import all EchoOT.PackedInstance

/-! The complete measured payload and poll suffix after the visible echo. -/

public section

namespace EchoOT.NativeSenderExtraction

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplaySharedActivation NativeReplayTimeline NativeSenderChoiceReadout
open NativeSenderReceipt SenderSoundness PackedInstance NativeSenderChoicePacked
open HonestSimulation ProofInterface

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)
variable (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
variable (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

omit [∀ i, Fintype (Q i)] in
theorem horizon_within (s : Cursor p B D ports i pub)
    (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i) :
    horizon s cap ≤ suffixBudget D i Z Adv cap := by
  unfold horizon Snapshot.rank suffixBudget
  apply Nat.mul_le_mul_right
  cases s.next <;> simp <;> omega

omit [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] in
private theorem every_both {T : Type} (prog : Timeline fits (Ref W R) T) (P P' : T → Prop)
    (a : prog.every P) (b : prog.every P') : prog.every (fun r => P r ∧ P' r) := by
  induction prog with
  | terminal r => exact ⟨a,b⟩
  | localStep _ next ih | oracle _ _ next ih => exact ih a b
  | observe _ next ih => exact fun l => ih l (a l) (b l)

include zCap aCap in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After recording an accepted echo, the staged payload and poll continuation
has exactly the native score from the same jointly retained state. -/
theorem payload_score (G : D.oracle.Table i)
    (ρ : Real.ReceiverTape (Bound p B D ports i pub G))
    (σ : Real.SenderTape (Bound p B D ports i pub G)) (b : Bool)
    (secrets : Real.Branches (primitives p B i pub).Secret)
    (selected : secrets b = ρ.secret)
    (s : Cursor p B D ports i pub)
    (hZ : s.envLeft ≤ Z.activations.eval i) (hA : s.sideLeft ≤ Adv.activations.eval i)
    (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (h : ReceiptHistory p D i (W := W) Z Adv cap) (q : Request)
    (received : confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h = some (.pending s q))
    (x : PackedRegev.Bits (p.challenge i)) (v : World Z Adv (R := R) i) :
    let Y := (replay (R := R) p B D ports i pub fits Z Adv room cap physical logical).replay m
    let I := Instance p B D ports
    let next := delivered I i pub s (echoStep s.endpoint x)
    (AdaptiveProof.Tail.observe (Y.afterEcho h x)
      (fun l => Y.terminal h l (lastOutput (primitives p B i pub) secrets b .extracted (Y.last h l)))).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    LocalUC.accept Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub)
      (cursorMap (native ρ σ b) (next.restore G)) v := by
  let I := Instance p B D ports
  let next := delivered I i pub s (echoStep s.endpoint x)
  let depth := suffixBudget D i Z Adv cap
  let raw := program (R := R) D i fits Z Adv I pub room next
  let tab := Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  let Y := (replay (R := R) p B D ports i pub fits Z Adv room cap physical logical).replay m
  let k (r : AtCut p B D ports i pub) := final (R := R) p B D ports i pub fits Z Adv room cap physical logical
    (some r) (lastOutput (primitives p B i pub) secrets b .extracted (classifyLast p B D ports i pub (some r)))
  have program_eq : payloadProgram (R := R) p B D ports i pub fits Z Adv room cap m h x = raw := by
    unfold payloadProgram
    rw [received]
  change (AdaptiveProof.Tail.observe (tagged (schedule D i fits physical logical depth
      (payloadProgram (R := R) p B D ports i pub fits Z Adv room cap m h x)) x)
      (fun l => Y.terminal h l (lastOutput _ secrets b .extracted (Y.last h l)))).score tab _ = _
  rw [tagged_score]
  have continuations : (fun l =>
      Y.terminal h (l,x) (lastOutput (primitives p B i pub) secrets b .extracted (Y.last h (l,x)))) =
      nextOrZero D i fits depth raw k := by
    funext l
    change final (R := R) p B D ports i pub fits Z Adv room cap physical logical
      (lastObservation (R := R) p B D ports i pub fits Z Adv room cap m h (l,x))
      (lastOutput _ secrets b .extracted
        (classifyLast p B D ports i pub (lastObservation (R := R) p B D ports i pub fits Z Adv room cap m h (l,x)))) = _
    unfold lastObservation nextOrZero
    dsimp only
    rw [program_eq]
    cases observation D i fits depth raw l <;> rfl
  rw [continuations, program_eq]
  have zLive : next.envLeft ≤ Z.activations.eval i := hZ
  have aLive : next.sideLeft ≤ Adv.activations.eval i := (Nat.sub_le _ _).trans hA
  have covers : raw.within depth := program_within D i fits Z Adv depth I pub room next cap zCap aCap
    (horizon_within p B D ports i pub Z Adv cap next zLive aLive)
  let good (r : AtCut p B D ports i pub) := samePhase I i pub next r ∧ Result.valid (stopped I i pub) next r
  have valid : raw.every good := every_both p D i fits raw _ _
    (run_phase I i pub fits Z Adv room G (next.rank+1) next)
    (NativeReplayScheduler.run_valid (endpoint I i pub) fits Z Adv (I.publicWord i {0} pub)
      room rfl (stopped I i pub) (next.rank+1) next)
  apply staged_accept_on D i fits Z Adv physical logical depth I pub room G ρ σ b next covers good valid k _ v
  intro leaf ok ψ
  cases leaf with
  | exhausted => simp [k,final,AdaptiveProof.Tail.score,measureProb,Result.restore,NativeCutMap.leafMap,NativeReplay.native]
  | output bit =>
    cases bit
    · simp [k,final,done,AdaptiveProof.Tail.score,Result.accepted,measureProb,
        Result.restore,NativeCutMap.leafMap,NativeReplay.native]
    · change measureProb (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory ψ))
        Finset.univ = ‖ψ‖ ^ 2
      rw [measureProb_univ]
      unfold NativeSenderChoiceReadout.attach
      rw [DomainQuery.norm_attach,DomainQuery.norm_attach,environmentMemory_norm fits Z Adv room]
  | pending t req =>
    have phase : t.endpoint.phase = .payload := ok.1
    have cut : (pending I i pub t req).isSome := ok.2.1
    obtain ⟨item,queued⟩ := Option.isSome_iff_exists.mp cut
    let output := lastOutput (primitives p B i pub) secrets b .extracted (classifyPayload item)
    let close := delivered I i pub t (closeStep t.endpoint output)
    have zRest : close.envLeft ≤ Z.activations.eval i := ok.2.2.1.trans zLive
    have aRest : close.sideLeft ≤ Adv.activations.eval i :=
      (Nat.sub_le _ _).trans (ok.2.2.2.trans aLive)
    have endFits : (closedProgram (R := R) p B D ports i pub fits Z Adv room close).within depth :=
      Script.within_mono _ (NativeReplayScheduler.run_within (endpoint I i pub) fits Z Adv
        (I.publicWord i {0} pub) room (fun _ _ => false) (close.rank+1) close cap zCap aCap)
        (horizon_within p B D ports i pub Z Adv cap close zRest aRest)
    have last : classifyLast p B D ports i pub (some (.pending t req)) = classifyPayload item := by
      change ((pending I i pub t req).map classifyPayload).getD .withheld = classifyPayload item
      rw [queued]
      rfl
    unfold k
    rw [last]
    exact final_payload p B D ports i pub fits Z Adv room cap physical logical G ρ σ b t req item phase
      queued secrets selected ψ endFits

end EchoOT.NativeSenderExtraction
