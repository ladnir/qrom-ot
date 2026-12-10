module

public import EchoOT.NativeSenderExtractionPayload
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.NativeSenderChoiceReadout
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.NativeReplayScheduler
import all EchoOT.PackedInstance

/-! Histories without a published key pair retain the same terminal path. -/

public section

namespace EchoOT.NativeSenderExtraction

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeReplayTimeline
open NativeSenderChoicePacked NativeSenderChoiceReadout NativeSenderReceipt PackedInstance
open ProofInterface

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)

set_option backward.isDefEq.respectTransparency false in
theorem absent_score (G : D.oracle.Table i) (secret : Fin (p.dim i) → ZMod (p.q i))
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap) (bit : Option Bool)
    (ended : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some ((bit.map Result.output).getD .exhausted))
    (v : World Z Adv (R := R) i) :
    (tail (R := R) p B D ports i pub fits Z Adv room cap physical logical secret).accept
      (D.tables i G) m .waiting
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    (noFirst (R := R) p B D ports i pub fits Z Adv room cap physical logical m .withheld).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) := by
  let I := Instance p B D ports
  let G₀ := referenceTable p B D i
  let ρ₀ : Real.ReceiverTape (Bound p B D ports i pub G₀) :=
    ⟨secret, zeroError p B D ports i pub G₀, logical⟩
  let σ₀ := dummySender p B D ports i pub
  let obs := NativeSenderChoice.observe (R := R) D i I pub fits Z Adv room cap
  let depth := suffixBudget D i Z Adv cap
  have covers : (suffix (R := R) D i fits I pub Z Adv room G₀ ρ₀ σ₀ G (obs m) .waiting).within depth := by
    change obs m = _ at ended
    rw [ended]
    cases bit <;> trivial
  change (continuation D i fits physical logical depth I pub Z Adv room G₀ ρ₀ σ₀ obs id).accept _ _ _ _ = _
  rw [continuation_evaluate D i fits physical logical depth I pub Z Adv room G₀ ρ₀ σ₀ obs id G m
    .waiting covers v]
  unfold noFirst
  cases bit with
  | none =>
    change obs m = some .exhausted at ended
    have actual : NativeSenderChoice.observe (R := R) D i I pub fits Z Adv room cap m = some .exhausted := ended
    rw [ended,actual]
    simp [suffix,Script.evaluate,Result.accepted,AdaptiveProof.Tail.score,measureProb]
  | some bit =>
    change obs m = some (.output bit) at ended
    have actual : NativeSenderChoice.observe (R := R) D i I pub fits Z Adv room cap m = some (.output bit) := ended
    rw [ended,actual]
    cases bit
    · simp [suffix,Script.evaluate,Result.accepted,done,AdaptiveProof.Tail.score,measureProb]
    · change ‖environmentMemory fits Z Adv room.zMemory room.aMemory v‖ ^ 2 =
        measureProb (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) Finset.univ
      rw [measureProb_univ]
      unfold NativeSenderChoiceReadout.attach
      rw [DomainQuery.norm_attach,DomainQuery.norm_attach]

set_option backward.isDefEq.respectTransparency false in
theorem collision_score (G : D.oracle.Table i) (secret : Fin (p.dim i) → ZMod (p.q i))
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap) (b : Bool)
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (v : World Z Adv (R := R) i) :
    (tail (R := R) p B D ports i pub fits Z Adv room cap physical logical secret).accept
      (D.tables i G) m (.abort b)
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    (noFirst (R := R) p B D ports i pub fits Z Adv room cap physical logical m .abort).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) := by
  let I := Instance p B D ports
  let G₀ := referenceTable p B D i
  let ρ₀ : Real.ReceiverTape (Bound p B D ports i pub G₀) :=
    ⟨secret, zeroError p B D ports i pub G₀, logical⟩
  let σ₀ := dummySender p B D ports i pub
  let ρ : Real.ReceiverTape (Bound p B D ports i pub G) :=
    ⟨secret, zeroError p B D ports i pub G, logical⟩
  let σ : Real.SenderTape (Bound p B D ports i pub G) :=
    ⟨σ₀.challenge, σ₀.challengeCoins, σ₀.proofCoins, σ₀.messageCoins⟩
  let obs := NativeSenderChoice.observe (R := R) D i I pub fits Z Adv room cap
  let depth := suffixBudget D i Z Adv cap
  let next := collisionSnapshot I i pub s
  have clocks (u : Snapshot (NativeSenderChoice.Short D i I pub)) (r : Request)
      (seen : obs m = some (.pending u r)) :
      u.envLeft ≤ Z.activations.eval i ∧ u.sideLeft ≤ Adv.activations.eval i :=
    (NativeSenderChoice.observe_pending (R := R) D i I pub fits Z Adv room cap m u r seen).2
  have covers := suffix_within (R := R) D i fits I pub Z Adv room G₀ ρ₀ σ₀ G
    (obs m) (.abort b) cap zCap aCap clocks
  have closedFits : (closedProgram (R := R) p B D ports i pub fits Z Adv room next).within depth :=
    Script.within_mono _ (NativeReplayScheduler.run_within (endpoint I i pub) fits Z Adv
      (I.publicWord i {0} pub) room (fun _ _ => false) (next.rank+1) next cap zCap aCap)
      (horizon_within p B D ports i pub Z Adv cap next
        ((Nat.sub_le _ _).trans (clocks s q issued).1) (clocks s q issued).2)
  calc
    _ = NativeSenderChoiceFlight.resumeScore D i I pub G₀ ρ₀ σ₀ Z Adv G s (.abort b) v :=
      continuation_accept D i fits physical logical _ I pub Z Adv room G₀ ρ₀ σ₀ obs id G m
        (.abort b) s q issued covers v
    _ = NativeSenderChoiceFlight.resumeScore D i I pub G ρ σ Z Adv G s (.abort b) v := rfl
    _ = _ := by
      unfold NativeSenderChoiceFlight.resumeScore noFirst
      rw [issued]
      rw [install_collision D i I pub G ρ σ b s]
      exact (finish_exact p B D ports i pub fits Z Adv room cap physical logical G ρ σ b next rfl closedFits v).symm

end EchoOT.NativeSenderExtraction
