module

public import EchoOT.NativeSenderExtractionPayload
public import EchoOT.NativeSenderReceiptReadback
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptStep
import all EchoOT.NativeSenderReceiptTag
import all EchoOT.SenderSoundness
import all EchoOT.NativeReplayScheduler
import all EchoOT.PackedInstance

/-! The selected staged verifier agrees with the native confirmation loop. -/

public section

namespace EchoOT.NativeSenderExtraction

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplaySharedActivation NativeReplayTimeline NativeSenderChoiceReadout
open NativeSenderReceipt SenderSoundness SenderSoundPrefix PackedInstance NativeSenderChoicePacked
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

include zCap aCap in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a published first flight the staged observer consumes the original
native confirmation packet and the subsequent payload and poll commands. -/
theorem confirmation_selected (G : D.oracle.Table i)
    (ρ : Real.ReceiverTape (Bound p B D ports i pub G))
    (σ : Real.SenderTape (Bound p B D ports i pub G)) (b : Bool)
    (secrets : Real.Branches (primitives p B i pub).Secret) (selected : secrets b = ρ.secret)
    (t : Real.Branches (p.Keys i)) (distinct : t false ≠ t true)
    (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some (.pending s q))
    (v : World Z Adv (R := R) i) :
    let I := Instance p B D ports
    ((replay (R := R) p B D ports i pub fits Z Adv room cap physical logical).tail
      (B.proofSystem i pub) (fun _ => secrets) .selected (D.tables i G) m (.sent b t)).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    LocalUC.accept Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub)
      (cursorMap (native ρ σ b) ((firstSnapshot I i pub s t).restore G)) v := by
  let I := Instance p B D ports
  let start := firstSnapshot I i pub s t
  let depth := suffixBudget D i Z Adv cap
  let C := replay (R := R) p B D ports i pub fits Z Adv room cap physical logical
  let S := B.proofSystem i pub
  let tab := Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  let ctx : Keys (primitives p B i pub) (D.tables i G).1 := ⟨t,b,secrets,distinct⟩
  let raw := program (R := R) D i fits Z Adv I pub room start
  let k (h : ReceiptHistory p D i (W := W) Z Adv cap) :=
    (C.replay m).continuation S (D.tables i G).2 h ((C.receive m h).frame ctx) .selected
  have runEq : confirmProgram (R := R) p B D ports i pub fits Z Adv room cap t m = raw := by
    unfold confirmProgram
    rw [issued]
  have familyEq : C.confirm m t = tagged (schedule D i fits physical logical depth raw) t := by
    change (confirmFamily (R := R) p B D ports i pub fits Z Adv room cap physical logical t).forHistory m = _
    unfold confirmFamily
    erw [ScheduleFamily.forHistory.eq_2]
    rw [family_schedule, runEq]
    rfl
  change ((C.tail S (fun _ => secrets) .selected (D.tables i G) m (.sent b t)).score tab _) = _
  simp only [FlightReplay.tail, dite_eq_left distinct]
  change (AdaptiveProof.Tail.observe (C.confirm m t) k).score tab _ = _
  rw [familyEq, tagged_score]
  have clocks := (NativeSenderChoice.observe_pending (R := R) D i I pub fits Z Adv room cap m s q issued).2
  have zLive : start.envLeft ≤ Z.activations.eval i := (Nat.sub_le _ _).trans clocks.1
  have aLive : start.sideLeft ≤ Adv.activations.eval i := clocks.2
  have covers : raw.within depth := program_within D i fits Z Adv depth I pub room start cap zCap aCap
    (horizon_within p B D ports i pub Z Adv cap start zLive aLive)
  apply histories_accept D i fits Z Adv I pub room start depth G v physical logical ρ σ b covers
  intro l leaf seen ψ
  let h := (l,t)
  have heard : confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h = some leaf := by
    unfold confirmObservation h
    dsimp only
    rw [runEq]
    exact seen
  have classified : C.receive m h = classifyReceipt p B D ports i pub (some leaf) := by
    change classifyReceipt p B D ports i pub (confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h) = _
    rw [heard]
  have noEchoWithheld : (C.replay m).noEcho h .withheld =
      done (R := R) p B D ports i pub fits leaf := by
    change noEcho (R := R) p B D ports i pub fits Z Adv room cap physical logical m h .withheld = _
    simp only [noEcho,heard]
    cases leaf <;> rfl
  change (k h).score tab _ = _
  unfold k
  rw [classified]
  cases leaf with
  | exhausted =>
    change ((C.replay m).noEcho h .withheld).score tab _ = 0
    rw [noEchoWithheld]
    change measureProb (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory ψ)) ∅ = 0
    simp [measureProb]
  | output bit =>
    change ((C.replay m).noEcho h .withheld).score tab _ = if bit then ‖ψ‖ ^ 2 else 0
    rw [noEchoWithheld]
    cases bit
    · change measureProb (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory ψ)) ∅ = 0
      simp [measureProb]
    · change measureProb (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory ψ))
        Finset.univ = ‖ψ‖ ^ 2
      rw [measureProb_univ]
      unfold NativeSenderChoiceReadout.attach
      rw [DomainQuery.norm_attach,DomainQuery.norm_attach,environmentMemory_norm fits Z Adv room]
  | pending r req =>
    have ok := pending_status I i pub fits Z Adv room G (start.rank+1) start r req l seen
    have phase : r.endpoint.phase = .confirmation t := ok.1
    obtain ⟨item,queued⟩ := Option.isSome_iff_exists.mp ok.2.1
    have rZ := ok.2.2.1.trans zLive
    have rA := ok.2.2.2.trans aLive
    let close := delivered I i pub r (abortStep r.endpoint)
    have closeFits : (closedProgram (R := R) p B D ports i pub fits Z Adv room close).within depth :=
      Script.within_mono _ (NativeReplayScheduler.run_within (endpoint I i pub) fits Z Adv
        (I.publicWord i {0} pub) room (fun _ _ => false) (close.rank+1) close cap zCap aCap)
        (horizon_within p B D ports i pub Z Adv cap close rZ ((Nat.sub_le _ _).trans rA))
    have noEchoAbort : (C.replay m).noEcho h .abort =
        finish (R := R) p B D ports i pub fits Z Adv room cap physical logical close := by
      change noEcho (R := R) p B D ports i pub fits Z Adv room cap physical logical m h .abort = _
      unfold noEcho
      rw [heard]
      rfl
    have abortScore := finish_exact p B D ports i pub fits Z Adv room cap physical logical G ρ σ b close rfl closeFits ψ
    have classifiedPending :
        classifyReceipt p B D ports i pub (some (.pending r req)) =
          classifyConfirmation (P := primitives p B i pub) item := by
      change ((pending I i pub r req).map classifyConfirmation).getD .withheld = _
      rw [queued]
      rfl
    have drop : ∀ packet : Item (primitives p B i pub),
        pending I i pub r req = some packet →
        classifyConfirmation (P := primitives p B i pub) packet = .abort →
        req.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (r.restore G)) =
          .resume (cursorMap (native ρ σ b) (close.restore G)) := by
      intro packet ready abort
      rcases packet with _ | (⟨_,_⟩ | _)
      · exact route_confirmation I i pub G ρ σ b r req t _ phase ready
      · cases abort
      · exact route_confirmation I i pub G ρ σ b r req t _ phase ready
    rw [classifiedPending]
    simp only [Result.restore,NativeCutMap.leafMap,NativeReplay.native]
    rcases item with _ | (⟨c,π⟩ | _)
    · rw [drop _ queued rfl]
      simp only [classifyConfirmation,Receipt.frame,Replay.continuation,noEchoAbort]
      exact abortScore
    · have routeEq := confirm_delivered p B D ports i pub G ρ σ b r req ctx c π phase queued rfl selected
      change req.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (r.restore G)) =
        .resume (cursorMap (native ρ σ b)
          ((delivered I i pub r (if verify S (D.tables i G).2 ctx c π then
              echoStep r.endpoint (echo ctx c .selected) else abortStep r.endpoint)).restore G)) at routeEq
      by_cases check : verify S (D.tables i G).2 ctx c π = true
      · rw [ite_eq_left check] at routeEq
        rw [routeEq]
        simp only [classifyConfirmation,Receipt.frame,Replay.continuation,check,↓reduceIte,lastOutput_eq]
        exact payload_score p B D ports i pub fits Z Adv room cap physical logical zCap aCap
          G ρ σ b secrets selected r rZ rA m h req heard (echo ctx c .selected) ψ
      · rw [ite_eq_right check] at routeEq
        rw [routeEq]
        simp only [classifyConfirmation,Receipt.frame,Replay.continuation,ite_eq_right check,noEchoAbort]
        exact abortScore
    · rw [drop _ queued rfl]
      simp only [classifyConfirmation,Receipt.frame,Replay.continuation,noEchoAbort]
      exact abortScore

end EchoOT.NativeSenderExtraction
