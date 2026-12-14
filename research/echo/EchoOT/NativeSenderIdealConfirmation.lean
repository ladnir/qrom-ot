module

public import EchoOT.NativeSenderIdealStaged
public import EchoOT.NativeSenderReceiptReadback
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.LocalUC
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptStep
import all EchoOT.NativeSenderReceiptTag
import all EchoOT.SenderSoundness
import all EchoOT.NativeReplayScheduler
import all EchoOT.PackedInstance

/-! The extracted verifier resumes at the native measured confirmation. -/

public section

namespace EchoOT.NativeSenderIdealReplay

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplaySharedActivation NativeReplayTimeline NativeSenderChoiceReadout
open NativeSenderReceipt SenderSoundness SenderSoundPrefix PackedInstance NativeSenderChoicePacked
open HonestSimulation ProofInterface NativeSenderExtraction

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
set_option backward.isDefEq.respectTransparency false in
private theorem consume (tape : SenderMachine.Tape (primitives p B i pub))
    (G : D.oracle.Table i) (b : Bool) (s : Snapshot (St (primitives p B i pub))) (q : Request)
    (item : Item (primitives p B i pub)) (queued : pending (Instance p B D ports) i pub s q = some item) :
    let I := Instance p B D ports
    let E := extractedEndpoint p B D ports i pub tape G b
    q.route E (s.restore G) = .resume
      ((NativeSenderReceipt.delivered I i pub s (receipt (primitives p B i pub) tape (B.proofSystem i pub) (D.tables i G)
        b s.endpoint item)).restore G) := by
  obtain ⟨w,rfl,decode,has⟩ := pending_delivery (Instance p B D ports) i pub s q item queued
  dsimp only
  change ((endpoint (Instance p B D ports) i pub).networkQuery.decode w = some .deliverToReceiver) at decode
  simp only [Request.route,sideStep,extractedEndpoint,withRoute,decode,call,shadowRoute,extractedWire,
    Execution.route,Prod.map,Snapshot.restore,has,acknowledge]
  rfl

include zCap aCap in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The staged observer retains the native measured history before computing
the extracted echo and both ideal payloads. -/
theorem confirmation_extracted (G : D.oracle.Table i)
    (ρ : Real.ReceiverTape (Bound p B D ports i pub G))
    (σ : Real.SenderTape (Bound p B D ports i pub G)) (b : Bool)
    (simTape : SenderMachine.Tape (primitives p B i pub))
    (selected : simTape.secret b = ρ.secret) (distinct : simTape.addresses false ≠ simTape.addresses true)
    (aligned : (Keys.mk (mr := (D.tables i G).1) simTape.addresses b simTape.secret distinct :
      Keys (primitives p B i pub) (D.tables i G).1).key = SenderMachine.keys (primitives p B i pub) simTape)
    (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some (.pending s q))
    (v : World Z Adv (R := R) i) :
    let I := Instance p B D ports
    let t := simTape.addresses
    ((replay (R := R) p B D ports i pub fits Z Adv room cap physical logical).tail
      (B.proofSystem i pub) (fun _ => simTape.secret) .extracted (D.tables i G) m (.sent b t)).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    LocalUC.accept Z Adv (extractedEndpoint p B D ports i pub simTape G b) (I.publicWord i {0} pub)
      ((firstSnapshot I i pub s t).restore G) v := by
  let I := Instance p B D ports
  let t := simTape.addresses
  have different : t false ≠ t true := distinct
  let start := firstSnapshot I i pub s t
  let depth := suffixBudget D i Z Adv cap
  let C := replay (R := R) p B D ports i pub fits Z Adv room cap physical logical
  let S := B.proofSystem i pub
  let tab := Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  let ctx : Keys (primitives p B i pub) (D.tables i G).1 := ⟨t,b,simTape.secret,distinct⟩
  let raw := program (R := R) D i fits Z Adv I pub room start
  let k (h : ReceiptHistory p D i (W := W) Z Adv cap) :=
    (C.replay m).continuation S (D.tables i G).2 h ((C.receive m h).frame ctx) .extracted
  have runEq : confirmProgram (R := R) p B D ports i pub fits Z Adv room cap t m = raw := by
    unfold confirmProgram
    rw [issued]
  have familyEq : C.confirm m t = tagged (schedule D i fits physical logical depth raw) t := by
    change (confirmFamily (R := R) p B D ports i pub fits Z Adv room cap physical logical t).forHistory m = _
    unfold confirmFamily
    erw [ScheduleFamily.forHistory.eq_2]
    rw [family_schedule, runEq]
    rfl
  change ((C.tail S (fun _ => simTape.secret) .extracted (D.tables i G) m (.sent b t)).score tab _) = _
  simp only [FlightReplay.tail, dite_eq_left different]
  change (AdaptiveProof.Tail.observe (C.confirm m t) k).score tab _ = _
  rw [familyEq, tagged_score]
  have clocks := (NativeSenderChoice.observe_pending (R := R) D i I pub fits Z Adv room cap m s q issued).2
  have zLive : start.envLeft ≤ Z.activations.eval i := (Nat.sub_le _ _).trans clocks.1
  have aLive : start.sideLeft ≤ Adv.activations.eval i := clocks.2
  have covers : raw.within depth := program_within D i fits Z Adv depth I pub room start cap zCap aCap
    (horizon_within p B D ports i pub Z Adv cap start zLive aLive)
  apply measured_cut p B D ports i pub simTape G b fits Z Adv room physical logical depth start covers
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
    let close := NativeSenderReceipt.delivered I i pub r (abortStep r.endpoint)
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
    have abortScore := (finish_exact p B D ports i pub fits Z Adv room cap physical logical
      G ρ σ b close rfl closeFits ψ).trans
      (stable_accept p B D ports i pub simTape G b ρ σ selected Z Adv close (Or.inr rfl) ψ).symm
    have classifiedPending :
        classifyReceipt p B D ports i pub (some (.pending r req)) =
          classifyConfirmation (P := primitives p B i pub) item := by
      change ((pending I i pub r req).map classifyConfirmation).getD .withheld = _
      rw [queued]
      rfl
    have step := consume p B D ports i pub simTape G b r req item queued
    rw [classifiedPending]
    simp only [Result.restore,NativeReplay.native]
    rw [step]
    rcases item with _ | (⟨c,π⟩ | _)
    · simp only [classifyConfirmation,Receipt.frame,Replay.continuation,noEchoAbort,receipt,phase]
      exact abortScore
    · have sameCheck : (((B.proofSystem i pub).verify
          (simTape.addresses,SenderMachine.keys (primitives p B i pub) simTape,c) π).run
          (D.tables i G).2).1 = verify S (D.tables i G).2 ctx c π := by
        unfold verify Keys.statement
        change _ = ((S.verify (simTape.addresses,ctx.key,c) π).run (D.tables i G).2).1
        rw [show ctx.key = _ from aligned]
      by_cases check : verify S (D.tables i G).2 ctx c π = true
      · have accepted := sameCheck.trans check
        simp only [classifyConfirmation,Receipt.frame,Replay.continuation,check,↓reduceIte,
          receipt,phase,accepted]
        let next := NativeSenderReceipt.delivered I i pub r (echoStep r.endpoint (echo ctx c .extracted))
        exact (payload_score p B D ports i pub fits Z Adv room cap physical logical zCap aCap
          G ρ σ b simTape.secret selected r rZ rA m h req heard (echo ctx c .extracted) ψ).trans
          (stable_accept p B D ports i pub simTape G b ρ σ selected Z Adv next (Or.inl rfl) ψ).symm
      · have rejected := fun h => check (sameCheck.symm.trans h)
        simp only [classifyConfirmation,Receipt.frame,Replay.continuation,ite_eq_right check,noEchoAbort,
          receipt,phase,ite_eq_right rejected]
        exact abortScore
    · simp only [classifyConfirmation,Receipt.frame,Replay.continuation,noEchoAbort,receipt,phase]
      exact abortScore

end EchoOT.NativeSenderIdealReplay
