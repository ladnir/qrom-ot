module

public import EchoOT.InteractiveSenderProof
public import EchoOT.InteractiveSenderTapeLaw
public import EchoOT.NativeSenderIdealConfirmation
public import EchoOT.NativeSenderChoiceTiming
public import EchoOT.NativeReference
public import EchoOT.HonestSimulationPacked
import all EchoOT.InteractiveSenderProof
import all EchoOT.InteractiveSender
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeSenderChoice
import all EchoOT.NativeSenderReceiptReadback
import all EchoOT.NativeSenderChoiceTiming
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.NativeSenderExtractionBound
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.SenderBound
import all EchoOT.SenderLWE
import all EchoOT.SenderSoundness
import all EchoOT.PackedInstance
import all EchoOT.PackedSender

/-! Resume the measured extraction observer with the exact eager
confirmation and the retained native actor state. -/

public section

namespace EchoOT.InteractiveSender

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeSenderChoiceReadout
open NativeSenderChoicePacked NativeSenderReceipt PackedInstance NativeSenderIdealReplay
open SenderSoundness SenderProgramming NativeSenderIdealTiming Cslib.Quantum
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
  {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
  (physical : D.oracle.Address i) (logical : p.Keys i)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i pub

omit [∀ j, Fintype (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem keys_labelled (ρ : Tape p B i pub) (j : Bool) :
    SenderMachine.keys Pr (labelledTape p B i pub ρ) j =
      SenderLWE.normalKey pub (labelledSeeds p B i pub ρ j).1 := by
  unfold SenderMachine.keys labelledTape labelledSeeds receiverSeed primitives PackedSender.primitives SenderLWE.normalKey
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a distinct issued flight, the two-decryption game runs the actual
native extracted endpoint with the same live residual and the programmed
table. The choice stays in the trusted continuation. -/
theorem issued_extracted (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (I) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (I) pub fits Z Adv room cap m = some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (b : Bool) (choice : NativeSenderChoice.choice (R := R) D i (I) pub fits Z Adv room cap m = some b)
    (ρ : Tape p B i pub) (distinct : (ρ false).opposite ≠ (ρ true).opposite) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
    let simTape := labelledTape p B i pub ρ
    let seeds := labelledSeeds p B i pub ρ
    let G := (D.tables i).symm (SenderLWE.labelledUpdate pub (D.tables i H) seeds)
    let v' := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical
      ((E.pre pub).branch (D.tables i H) m)
    F.protocol.labelled .extracted pub (D.tables i H) seeds m =
      LocalUC.accept Z Adv (extractedEndpoint p B D ports i pub simTape G b) ((I).publicWord i {0} pub)
        ((firstSnapshot (I) i pub s simTape.addresses).restore G) v' := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
  let simTape := labelledTape p B i pub ρ
  let seeds := labelledSeeds p B i pub ρ
  let G := (D.tables i).symm (SenderLWE.labelledUpdate pub (D.tables i H) seeds)
  let t := simTape.addresses
  let u := (E.pre pub).branch (D.tables i H) m
  let ψ := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical u
  let rcv : Real.ReceiverTape (Bound p B D ports i pub G) :=
    ⟨simTape.secret b,zeroError p B D ports i pub G,logical⟩
  let base := dummySender p B D ports i pub
  let snd : Real.SenderTape (Bound p B D ports i pub G) :=
    ⟨base.challenge,base.challengeCoins,base.proofCoins,base.messageCoins⟩
  have gt : D.tables i G = SenderLWE.labelledUpdate pub (D.tables i H) seeds :=
    (D.tables i).apply_symm_apply _
  have distinctSeeds : (seeds false).2 ≠ (seeds true).2 := distinct
  have different : t false ≠ t true := distinct
  have aligned : (Keys.mk (mr := (D.tables i G).1) t b simTape.secret different : Keys Pr (D.tables i G).1).key =
      SenderMachine.keys Pr simTape := by
    funext j
    rw [keys_labelled]
    change t j + (D.tables i G).1 (t (!j)) = SenderLWE.normalKey pub (seeds j).1
    have addresses (r : Bool) : t r = (seeds r).2 := rfl
    rw [gt, addresses, addresses]
    have keys := programmed_keys (D.tables i H) (SenderLWE.normalKey pub (seeds false).1)
      (seeds true).2 (seeds false).2 (SenderLWE.normalKey pub (seeds true).1) different false j
    cases j <;> simpa only [SenderLWE.labelledUpdate,SenderProgramming.orient, ↓reduceIte, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, Bool.true_eq_false] using keys
  have lifted : u = attach D i fits physical logical
      (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) :=
    NativeSenderChoice.branch_lifted D i (I) pub fits Z Adv room cap physical logical H v zCap aCap
      unit m (.pending s q) issued
  have after := confirmation_extracted p B D ports i pub fits Z Adv room cap physical logical zCap aCap
    G rcv snd b simTape rfl different aligned m s q issued ψ
  have chosen : (F).protocol.choice pub m = some b := choice
  change (F).protocol.labelled .extracted pub (D.tables i H) seeds m = _
  unfold SenderBound.Protocol.labelled SenderBound.Protocol.current SenderBound.Protocol.networkFlight
  rw [chosen]
  simp only [Option.isSome_some, ↓reduceIte, distinctSeeds]
  rw [← gt]
  simp only [Equiv.symm_apply_apply]
  change ((NativeSenderExtraction.replay (R := R) p B D ports i pub fits Z Adv room cap physical logical).tail
    (B.proofSystem i pub) (fun _ => simTape.secret) .extracted (D.tables i G) m (.sent b t)).score
    (ProofInterface.Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) u = _
  rw [lifted]
  exact after

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- With no first flight, the extraction game preserves the terminal
record and the Born weight of the original measured history. -/
theorem unissued_extracted (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (bit : Option Bool)
    (ended : NativeSenderChoice.observe (R := R) D i (I) pub fits Z Adv room cap m =
      some ((bit.map Result.output).getD .exhausted))
    (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i)) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
    F.protocol.labelled .extracted pub (D.tables i H) seeds m =
      if bit = some true then ‖(E.pre pub).branch (D.tables i H) m‖ ^ 2 else 0 := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
  have absent : F.protocol.choice pub m = none := by
    change NativeSenderChoice.choice (R := R) D i (I) pub fits Z Adv room cap m = none
    unfold NativeSenderChoice.choice
    rw [ended]
    cases bit <;> rfl
  change (F).protocol.labelled .extracted pub (D.tables i H) seeds m =
    if bit = some true then ‖(E.pre pub).branch (D.tables i H) m‖ ^ 2 else 0
  unfold SenderBound.Protocol.labelled SenderBound.Protocol.current SenderBound.Protocol.networkFlight
  rw [absent]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, FlightReplay.tail]
  change (NativeSenderExtraction.noFirst (R := R) p B D ports i pub fits Z Adv room cap physical logical m .withheld).score
    (ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) _ = _
  unfold NativeSenderExtraction.noFirst
  rw [ended]
  rcases bit with _ | (_ | _)
  · simp [AdaptiveProof.Tail.score, measureProb]
  · simp [NativeSenderExtraction.done, Result.accepted, AdaptiveProof.Tail.score, measureProb]
  · simp [NativeSenderExtraction.done, Result.accepted, AdaptiveProof.Tail.score, measureProb_univ]
    rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A tied address switches to the actual eager collision endpoint on the
unchanged oracle and retains all remaining actor activations. -/
theorem collision_extracted (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (I) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (I) pub fits Z Adv room cap m = some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (b : Bool) (choice : NativeSenderChoice.choice (R := R) D i (I) pub fits Z Adv room cap m = some b)
    (ρ : Tape p B i pub) (tied : (ρ false).opposite = (ρ true).opposite) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
    let simTape := labelledTape p B i pub ρ
    let seeds := labelledSeeds p B i pub ρ
    let v' := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical
      ((E.pre pub).branch (D.tables i H) m)
    F.protocol.labelled .extracted pub (D.tables i H) seeds m =
      LocalUC.accept Z Adv (extractedEndpoint p B D ports i pub simTape H b) ((I).publicWord i {0} pub)
        ((collisionSnapshot (I) i pub s).restore H) v' := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
  let simTape := labelledTape p B i pub ρ
  let seeds := labelledSeeds p B i pub ρ
  let u := (E.pre pub).branch (D.tables i H) m
  let ψ := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical u
  let rcv : Real.ReceiverTape (Bound p B D ports i pub H) :=
    ⟨simTape.secret b,zeroError p B D ports i pub H,logical⟩
  let base := dummySender p B D ports i pub
  let snd : Real.SenderTape (Bound p B D ports i pub H) :=
    ⟨base.challenge,base.challengeCoins,base.proofCoins,base.messageCoins⟩
  let next := collisionSnapshot (I) i pub s
  have same : (seeds false).2 = (seeds true).2 := tied
  have chosen : F.protocol.choice pub m = some b := choice
  have pad : u = attach D i fits physical logical
      (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) :=
    NativeSenderChoice.branch_lifted D i (I) pub fits Z Adv room cap physical logical H v zCap aCap
      unit m (.pending s q) issued
  have clocks := (NativeSenderChoice.observe_pending (R := R) D i (I) pub fits Z Adv room cap m s q issued).2
  have covered : (NativeSenderExtraction.closedProgram (R := R) p B D ports i pub fits Z Adv room next).within
      (suffixBudget D i Z Adv cap) := by
    apply NativeReplayTimeline.Script.within_mono _ (NativeReplayScheduler.run_within
      (endpoint (I) i pub) fits Z Adv ((I).publicWord i {0} pub) room (fun _ _ => false)
      (next.rank+1) next cap zCap aCap)
    exact NativeSenderExtraction.horizon_within p B D ports i pub Z Adv cap next
      ((Nat.sub_le _ _).trans clocks.1) clocks.2
  have scored := (NativeSenderExtraction.finish_exact p B D ports i pub fits Z Adv room cap physical logical
    H rcv snd b next rfl covered ψ).trans
    (stable_accept p B D ports i pub simTape H b rcv snd rfl Z Adv next (Or.inr rfl) ψ).symm
  change (F).protocol.labelled .extracted pub (D.tables i H) seeds m = _
  unfold SenderBound.Protocol.labelled SenderBound.Protocol.current SenderBound.Protocol.networkFlight
  rw [chosen]
  simp only [Option.isSome_some, ↓reduceIte, same, FlightReplay.tail]
  unfold SenderLWE.labelledUpdate SenderProgramming.updated
  rw [ite_eq_left same]
  change (NativeSenderExtraction.noFirst (R := R) p B D ports i pub fits Z Adv room cap physical logical m .abort).score
    (ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) u = _
  unfold NativeSenderExtraction.noFirst
  rw [issued, pad]
  exact scored

/-- The eager continuation at the measured honest-choice cut. -/
noncomputable def eagerPending (H : D.oracle.Table i)
    (s : Snapshot (NativeSenderChoice.Short D i (I) pub)) (b : Bool) (ρ : Tape p B i pub)
    (v : World Z Adv (R := R) i) : ℝ :=
  let simTape := labelledTape p B i pub ρ
  let packet := simTape.addresses
  if packet false = packet true then
    LocalUC.accept Z Adv (extractedEndpoint p B D ports i pub simTape H b) ((I).publicWord i {0} pub)
      ((collisionSnapshot (I) i pub s).restore H) v
  else
    let G := (D.tables i).symm (SenderLWE.labelledUpdate pub (D.tables i H) (labelledSeeds p B i pub ρ))
    LocalUC.accept Z Adv (extractedEndpoint p B D ports i pub simTape G b) ((I).publicWord i {0} pub)
      ((firstSnapshot (I) i pub s packet).restore G) v

omit [∀ j, Fintype (Q j)] in
theorem eagerPending_smul (H : D.oracle.Table i)
    (s : Snapshot (NativeSenderChoice.Short D i (I) pub)) (b : Bool) (ρ : Tape p B i pub)
    (c : ℂ) (v : World Z Adv (R := R) i) :
    eagerPending p B D ports i pub Z Adv H s b ρ (c • v) =
      ‖c‖ ^ 2 * eagerPending p B D ports i pub Z Adv H s b ρ v := by
  by_cases tied : (labelledTape p B i pub ρ).addresses false = (labelledTape p B i pub ρ).addresses true <;>
    simp only [eagerPending, tied, ↓reduceIte] <;> apply LocalUC.NativeReference.accept_smul

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Factor the retained state into its original Born weight and the
normalized native continuation used in the timing comparison. -/
theorem extracted_pending_weight (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (I) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (I) pub fits Z Adv room cap m = some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (b : Bool) (choice : NativeSenderChoice.choice (R := R) D i (I) pub fits Z Adv room cap m = some b)
    (ρ : Tape p B i pub) :
    let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
    let residual := choiceResidual D i (I) pub fits Z Adv room cap physical logical H v unit m
    F.protocol.labelled .extracted pub (D.tables i H) (labelledSeeds p B i pub ρ) m =
      choiceWeight D i (I) pub fits Z Adv room cap physical logical H v unit m *
        eagerPending p B D ports i pub Z Adv H s b ρ residual := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
  let ψ := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical
    ((E.pre pub).branch (D.tables i H) m)
  have native : F.protocol.labelled .extracted pub (D.tables i H) (labelledSeeds p B i pub ρ) m =
      eagerPending p B D ports i pub Z Adv H s b ρ ψ := by
    unfold eagerPending
    have keys (j : Bool) : (labelledTape p B i pub ρ).addresses j = (ρ j).opposite := rfl
    simp only [keys]
    by_cases tied : (ρ false).opposite = (ρ true).opposite
    · simp only [tied, ↓reduceIte]
      exact collision_extracted p B D ports i pub fits Z Adv room cap physical logical H v unit m s q issued
        zCap aCap b choice ρ tied
    · simp only [tied, ↓reduceIte]
      exact issued_extracted p B D ports i pub fits Z Adv room cap physical logical H v unit m s q issued
        zCap aCap b choice ρ tied
  change _ = choiceWeight D i (I) pub fits Z Adv room cap physical logical H v unit m * _
  have scale := choiceResidual_scale D i (I) pub fits Z Adv room cap physical logical H v unit zCap aCap m
  change (‖(E.pre pub).branch (D.tables i H) m‖ : ℂ) •
    choiceResidual D i (I) pub fits Z Adv room cap physical logical H v unit m = ψ at scale
  rw [native, ← scale]
  rw [eagerPending_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  unfold choiceWeight
  rfl

/-- The private eager observation rule uses the earlier measured history,
including histories that finish before an honest choice. -/
noncomputable def eagerHistory (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (ρ : Tape p B i pub) (m : NativeHistory p B D ports i pub (W := W) Z Adv cap) : ℝ :=
  let w := choiceWeight D i (I) pub fits Z Adv room cap physical logical H v unit m
  match NativeSenderChoice.observe (R := R) D i (I) pub fits Z Adv room cap m with
  | some (.pending s _) =>
    let b := (NativeSenderChoice.choice (R := R) D i (I) pub fits Z Adv room cap m).getD false
    w * eagerPending p B D ports i pub Z Adv H s b ρ
      (choiceResidual D i (I) pub fits Z Adv room cap physical logical H v unit m)
  | some (.output true) => w
  | _ => 0

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem extracted_history (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (ρ : Tape p B i pub) (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap) :
    let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
    F.protocol.labelled .extracted pub (D.tables i H) (labelledSeeds p B i pub ρ) m =
      eagerHistory p B D ports i pub fits Z Adv room cap physical logical H v unit ρ m := by
  obtain ⟨r,seen⟩ := NativeSenderChoice.observe_some (R := R) D i (I) pub fits Z Adv room cap zCap aCap m
  cases r with
  | exhausted =>
    simp only [eagerHistory,seen]
    exact unissued_extracted p B D ports i pub fits Z Adv room cap physical logical H v unit m none seen _
  | output b =>
    have h := unissued_extracted p B D ports i pub fits Z Adv room cap physical logical H v unit m (some b) seen
      (labelledSeeds p B i pub ρ)
    cases b
    · simpa only [eagerHistory,seen,Option.some.injEq,Bool.false_eq_true,↓reduceIte] using h
    · simp only [eagerHistory,seen]
      apply h.trans
      unfold choiceWeight
      rfl
  | pending s q =>
    obtain ⟨b,chosen⟩ := Option.isSome_iff_exists.mp
      (NativeSenderChoice.observe_pending (R := R) D i (I) pub fits Z Adv room cap m s q seen).1
    have current : NativeSenderChoice.choice (R := R) D i (I) pub fits Z Adv room cap m = some b := by
      unfold NativeSenderChoice.choice
      simp only [seen,Option.bind_some,chosen]
    simp only [eagerHistory,seen,current,Option.getD_some]
    exact extracted_pending_weight p B D ports i pub fits Z Adv room cap physical logical H v unit
      m s q seen zCap aCap b current ρ

variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

open scoped BigOperators

attribute [local instance] InteractiveSender.receiverFinite

local instance extractionTableFinite : Fintype (D.oracle.Table i) := by
  let _ := D.oracle.finite i
  infer_instance

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact averaged eager score under the same two independently drawn native
labelled tapes that initialize the logical ideal simulator. -/
theorem extractionScore_eager
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap) :
    extractionScore p B D ports i fits Z Adv room cap physical logical v unit =
      𝔼 pub : p.Matrix i, ProofInterface.average (D.oracle.sample i) fun H =>
        ProofInterface.average (draw p B i pub) fun ρ =>
          ∑ m : NativeHistory p B D ports i pub (W := W) Z Adv cap,
            eagerHistory p B D ports i pub fits Z Adv room cap physical logical H v unit ρ m := by
  let F := NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
  change F.protocol.output (fieldNoise p B i) .extracted = _
  unfold SenderBound.Protocol.output
  apply Finset.expect_congr rfl
  intro A _
  rw [← HonestSimulation.Packed.average_tables p D i]
  apply congrArg (ProofInterface.average (D.oracle.sample i))
  funext H
  refine (seed_average p B i A (fun s => ∑ m,
    F.protocol.labelled .extracted A (D.tables i H) s m)).symm.trans ?_
  apply congrArg (ProofInterface.average (draw p B i A))
  funext ρ
  exact Finset.sum_congr rfl fun m _ =>
    extracted_history p B D ports i A fits Z Adv room cap physical logical H v unit ρ m zCap aCap

end EchoOT.InteractiveSender