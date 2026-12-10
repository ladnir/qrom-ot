module

public import EchoOT.NativeSenderExtractionIssued
public import EchoOT.NativeSenderExtractionAbsent
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.NativeSenderExtractionBound
import all EchoOT.NativeSenderChoice
import all EchoOT.SenderLWE
import all EchoOT.SenderBound
import all EchoOT.PackedInstance

/-! The sampled native labelled endpoint is the selected sparse-soundness game. -/

public section

namespace EchoOT.NativeSenderExtraction

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeSenderChoiceReadout
open NativeSenderChoicePacked NativeSenderReceipt PackedInstance SenderProgramming

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)
variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
variable (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
variable (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)

include zCap aCap in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem labelled_eq_at (A : p.Matrix i) (H : D.oracle.Table i)
    (m : NativeHistory p B D ports i A (W := W) Z Adv cap)
    (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i)) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
    E.labelledBranch A (D.tables i H) m seeds = F.protocol.labelled .selected A (D.tables i H) seeds m := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
  let I := Instance p B D ports
  let u := (E.pre A).branch (D.tables i H) m
  let ψ := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical u
  let obs := NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap
  obtain ⟨r, seen⟩ := NativeSenderChoice.observe_some (R := R) D i I A fits Z Adv room cap zCap aCap m
  change obs m = some r at seen
  have pad : u = attach D i fits physical logical
      (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) :=
    NativeSenderChoice.branch_lifted D i I A fits Z Adv room cap physical logical H v zCap aCap unit m r seen
  have unissued (bit : Option Bool) (ended : obs m = some ((bit.map Result.output).getD .exhausted)) :
      E.labelledBranch A (D.tables i H) m seeds = F.protocol.labelled .selected A (D.tables i H) seeds m := by
    have absent : E.choose A m = none := by
      change NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap m = none
      unfold NativeSenderChoice.choice
      simp only [obs] at ended
      rw [ended]
      cases bit <;> rfl
    have same : F.protocol.choice A m = none := absent
    unfold SenderLWE.Replay.labelledBranch SenderLWE.Replay.roleBranch
    unfold SenderBound.Protocol.labelled SenderBound.Protocol.current SenderBound.Protocol.networkFlight
    rw [absent,same]
    simp only [Option.getD_none,Option.isSome_none,Bool.false_eq_true,↓reduceIte,flight,
      SenderSoundness.FlightReplay.tail]
    change (tail (R := R) p B D ports i A fits Z Adv room cap physical logical (seeds false).1.1).accept
      (D.tables i H) m .waiting u =
      (noFirst (R := R) p B D ports i A fits Z Adv room cap physical logical m .withheld).score
        (ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) u
    rw [pad]
    exact absent_score p B D ports i A fits Z Adv room cap physical logical H (seeds false).1.1 m bit ended ψ
  cases r with
  | exhausted => exact unissued none seen
  | output bit => exact unissued (some bit) seen
  | pending s q =>
    obtain ⟨b,chosen⟩ := Option.isSome_iff_exists.mp
      (NativeSenderChoice.observe_pending (R := R) D i I A fits Z Adv room cap m s q seen).1
    have chosenNow : E.choose A m = some b := by
      change NativeSenderChoice.choice (R := R) D i I A fits Z Adv room cap m = some b
      unfold NativeSenderChoice.choice
      simp only [obs] at seen
      simp only [seen,Option.bind_some,chosen]
    by_cases tied : (seeds false).2 = (seeds true).2
    · let G := (D.tables i).symm (SenderLWE.labelledUpdate A (D.tables i H) seeds)
      have table : D.tables i G = SenderLWE.labelledUpdate A (D.tables i H) seeds := (D.tables i).apply_symm_apply _
      have same : F.protocol.choice A m = some b := chosenNow
      have issuedEq := E.labelledBranch_issued A (D.tables i H) m seeds (b := b) chosenNow
      change E.labelledBranch A (D.tables i H) m seeds = _
      rw [issuedEq,ite_eq_left tied]
      unfold SenderBound.Protocol.labelled SenderBound.Protocol.current SenderBound.Protocol.networkFlight
      rw [same]
      simp only [Option.isSome_some,↓reduceIte,tied,SenderSoundness.FlightReplay.tail]
      rw [← table]
      change (tail (R := R) p B D ports i A fits Z Adv room cap physical logical (seeds b).1.1).accept
        (D.tables i G) m (.abort b) u =
        (noFirst (R := R) p B D ports i A fits Z Adv room cap physical logical m .abort).score
          (ProofInterface.Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) u
      rw [pad]
      exact collision_score p B D ports i A fits Z Adv room cap physical logical G (seeds b).1.1 m b s q seen zCap aCap ψ
    · exact issued_labelled_eq p B D ports i A fits Z Adv room cap physical logical H v unit m s q seen
        zCap aCap b chosenNow seeds tied

include zCap aCap in
/-- All branches of the native LWE endpoint enter the sparse soundness game,
including first-flight collisions and termination before the first flight. -/
theorem labelled_eq (noise : PMF (ZMod (p.q i))) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
    E.labelledNormal noise = F.protocol.output noise .selected := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
  change E.labelledNormal noise = F.protocol.output noise .selected
  have branch (A : p.Matrix i) (H : ProofInterface.Tables (p.Keys i) (Q i) (V i))
      (m : NativeHistory p B D ports i A (W := W) Z Adv cap)
      (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i)) :
      E.labelledBranch A H m seeds = F.protocol.labelled .selected A H seeds m := by
    have eq := labelled_eq_at p B D ports i fits Z Adv room cap physical logical v unit zCap aCap A
      ((D.tables i).symm H) m seeds
    simpa only [(D.tables i).apply_symm_apply] using eq
  simp only [SenderLWE.Replay.labelledNormal,SenderBound.Protocol.output]
  apply Finset.expect_congr rfl
  intro A _
  apply Finset.expect_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
  intro H _
  apply congrArg (ProofInterface.average (SenderLWE.seedLaw (N := p.rows i) (n := p.dim i) noise))
  funext zero
  apply congrArg (ProofInterface.average (SenderLWE.seedLaw (N := p.rows i) (n := p.dim i) noise))
  funext one
  exact Finset.sum_congr rfl fun m _ => branch A H m (SenderLWE.label false zero one)

include zCap aCap in
/-- The native real experiment reaches the extracted macro endpoint with
one LWE replay and one admitted sparse proof adversary. -/
theorem native_to_extracted
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (tests : let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
      ∀ A, F.protocol.TestClass A)
    {ε : ℝ}
    (sound : let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
      ∀ A, F.protocol.Sound A (tests A) ε)
    (admitted : let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
      ∀ A (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i)),
        (∀ j, seeds j ∈ (SenderLWE.seedLaw (fieldNoise p B i)).support) →
        (tests A).soundness (F.protocol.sparseTest F.receipt A seeds)) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
    let noise := fieldNoise p B i
    |(Instance p B D ports).realAccept i {0} Z Adv v - F.protocol.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss (p.q i) (p.rows i) (suffixBudget D i Z Adv cap) +
        SenderLWE.advantage noise (E.reduction noise) + ε := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
  let noise := fieldNoise p B i
  have first := native_raw_to_labelled p B D ports i fits Z Adv room cap physical logical v unit zCap aCap
  have eq : E.labelledNormal noise = F.protocol.output noise .selected :=
    labelled_eq p B D ports i fits Z Adv room cap physical logical v unit zCap aCap noise
  change |(Instance p B D ports).realAccept i {0} Z Adv v - E.labelledNormal noise| ≤ _ at first
  rw [eq] at first
  exact (abs_sub_le _ (F.protocol.output noise .selected) _).trans (add_le_add first
    (selected_to_extracted p B D ports i fits Z Adv room cap physical logical v unit spacing tests sound admitted))

end EchoOT.NativeSenderExtraction
