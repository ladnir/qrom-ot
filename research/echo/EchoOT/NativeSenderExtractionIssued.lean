module

public import EchoOT.NativeSenderExtractionConfirm
public import EchoOT.NativeSenderExtractionBound
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.NativeSenderExtractionBound
import all EchoOT.NativeSenderExtractionSplice
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.SenderBound
import all EchoOT.PackedInstance

/-! Identify the native LWE continuation with the sparse soundness experiment
on every first flight that enters the network. -/

public section

namespace EchoOT.NativeSenderExtraction

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeSenderChoiceReadout
open NativeSenderChoicePacked NativeSenderReceipt PackedInstance HonestSimulation

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sparse verifier runs from the exact native labelled-normal branch.
The controller's retained state and both oracle domains are shared by the
two descriptions of the receipt, echo, payload and poll. -/
theorem issued_labelled_eq (H : D.oracle.Table i) (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (b : Bool) (choice : NativeSenderChoice.choice (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m = some b)
    (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i))
    (distinct : (seeds false).2 ≠ (seeds true).2) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
    E.labelledBranch pub (D.tables i H) m seeds = F.protocol.labelled .selected pub (D.tables i H) seeds m := by
  let I := Instance p B D ports
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let F := experiment p B D ports i fits Z Adv room cap physical logical v unit
  let sk := fun j => (seeds j).1.1
  let t := SenderLWE.labelledAddresses seeds
  let G := (D.tables i).symm (SenderLWE.labelledUpdate pub (D.tables i H) seeds)
  let u := (E.pre pub).branch (D.tables i H) m
  let ψ := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical u
  let ρ : Real.ReceiverTape (Bound p B D ports i pub G) := ⟨sk b, zeroError p B D ports i pub G, logical⟩
  let σ₀ := dummySender p B D ports i pub
  let σ : Real.SenderTape (Bound p B D ports i pub G) :=
    ⟨σ₀.challenge, σ₀.challengeCoins, σ₀.proofCoins, σ₀.messageCoins⟩
  let initial := cursorMap (native ρ σ b) ((firstSnapshot I i pub s t).restore G)
  have installed := labelled_at_receipt p B D ports i pub fits Z Adv room cap physical logical H v unit
    m s q issued zCap aCap b choice seeds distinct
  have atCursor : confirmationScore p B D ports i pub Z Adv logical G (sk b) b t s ψ =
      LocalUC.accept Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub) initial ψ := by
    refine (installed_receipt_eq D i I pub G ρ σ b Z Adv s t ψ).trans ?_
    unfold NativeSenderChoiceFlight.resumeScore
    rw [install_sent D i I pub G ρ σ b s t]
  have staged := confirmation_selected p B D ports i pub fits Z Adv room cap physical logical zCap aCap
    G ρ σ b sk rfl t distinct m s q issued ψ
  have pad : u = attach D i fits physical logical
      (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) :=
    NativeSenderChoice.branch_lifted D i I pub fits Z Adv room cap physical logical H v zCap aCap
      unit m (.pending s q) issued
  have table : D.tables i G = SenderLWE.labelledUpdate pub (D.tables i H) seeds :=
    (D.tables i).apply_symm_apply _
  change E.labelledBranch pub (D.tables i H) m seeds = F.protocol.labelled .selected pub (D.tables i H) seeds m
  refine installed.trans (atCursor.trans (staged.symm.trans ?_))
  have chosen : F.protocol.choice pub m = some b := choice
  unfold SenderBound.Protocol.labelled SenderBound.Protocol.current SenderBound.Protocol.networkFlight
  rw [chosen]
  simp only [Option.isSome_some, ↓reduceIte, distinct]
  rw [← table]
  change _ = ((replay (R := R) p B D ports i pub fits Z Adv room cap physical logical).tail
    (B.proofSystem i pub) (fun _ => sk) .selected (D.tables i G) m (.sent b t)).score
    (ProofInterface.Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)) u
  rw [pad]

end EchoOT.NativeSenderExtraction
