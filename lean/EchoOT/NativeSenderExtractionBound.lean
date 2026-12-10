module

public import EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.PackedInstance
import all EchoOT.SenderBound
import all EchoOT.SenderSoundPrefix

/-! The sparse proof observer for the staged native corrupt-sender execution. -/

public section

namespace EchoOT.NativeSenderExtraction

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors PackedInstance
open NativeSenderChoiceReadout NativeSenderReceipt SenderSoundness

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : NativeReplayScheduler.Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)
variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

noncomputable def experiment :
    PackedSenderBound.Experiment (p.q i) (p.rows i) (p.dim i) (p.challenge i) (p.message i)
      (D i).answerWidth (Q i) (V i) (NativeSenderChoice.PrefixWork (R := R) D i fits)
      (PreHistory p B D ports i (0 : p.Matrix i) (W := W) Z Adv cap)
      (ReceiptHistory p D i (W := W) Z Adv cap) (PayloadHistory p D i (W := W) Z Adv cap)
      (Proof i) (PC i) (SC i) (p.packing i) (p.packing_pos i) (p.bound i) :=
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  { defaultProof := B.defaultValue i
    scheme := B.proofSystem i
    mrCode := E.mr
    proofCode := E.proof
    state := E.initial
    normalized := E.normalized
    before := E.before
    choice := E.choose
    after := fun A => replay (R := R) p B D ports i A fits Z Adv room cap physical logical
    receipt := fun A t => confirmFamily (R := R) p B D ports i A fits Z Adv room cap physical logical t
    receipt_eq := fun _ _ _ => rfl }

theorem receipt_queries (A : p.Matrix i) (t : Real.Branches (p.Keys i)) :
    ((experiment p B D ports i fits Z Adv room cap physical logical v unit).receipt A t).queries =
      suffixBudget D i Z Adv cap := by
  exact family_queries D i fits physical logical (suffixBudget D i Z Adv cap)
    (confirmProgram (R := R) p B D ports i A fits Z Adv room cap t)

/-- One sparse observer per setup and pair of seeds suffices for the actual
staged receipt schedule. Both logical tables remain in the query interface. -/
theorem selected_to_extracted
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (tests : let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
      ∀ A, E.protocol.TestClass A)
    {ε : ℝ}
    (sound : let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
      ∀ A, E.protocol.Sound A (tests A) ε)
    (admitted : let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
      ∀ A (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i)),
        (∀ j, seeds j ∈ (SenderLWE.seedLaw (fieldNoise p B i)).support) →
        (tests A).soundness (E.protocol.sparseTest E.receipt A seeds)) :
    let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
    let noise := fieldNoise p B i
    |E.protocol.output noise .selected - E.protocol.output noise .extracted| ≤ ε := by
  let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
  let noise := fieldNoise p B i
  change |E.protocol.output noise .selected - E.protocol.output noise .extracted| ≤ ε
  exact E.protocol.sparse_soundness E.receipt E.receipt_eq noise
    (E.normal_on_support noise (fieldNoise_supported p B i)) (E.challenge_correct spacing) tests sound admitted

theorem sparse_queries
    (A : p.Matrix i) (seeds : SenderBound.Protocol.Seeds (p.q i) (p.rows i) (p.dim i)) :
    let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
    MeasuredQueries.queries (E.protocol.sparseTest E.receipt A seeds).pre.schedule ≤
      2 * suffixBudget D i Z Adv cap := by
  let E := experiment p B D ports i fits Z Adv room cap physical logical v unit
  let bound := suffixBudget D i Z Adv cap
  change MeasuredQueries.queries (E.protocol.sparseTest E.receipt A seeds).pre.schedule ≤ 2 * bound
  rw [E.protocol.sparse_queries, receipt_queries p B D ports i fits Z Adv room cap physical logical v unit]
  have pre : MeasuredQueries.queries (E.protocol.before A) ≤ bound :=
    NativeSenderChoicePacked.replay_queryCap p B D ports i fits Z Adv room cap physical logical v unit A
  simpa only [two_mul] using Nat.add_le_add_right pre bound

end EchoOT.NativeSenderExtraction
