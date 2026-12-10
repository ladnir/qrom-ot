module

public import EchoOT.NativeSenderExtractionEquivalence

/-! The corrupt-sender extraction reduction uses the actual one-sample
LWE and sparse soundness games, including their original oracle laws. -/

public section

namespace EchoOT.InteractiveSender

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderChoiceReadout NativeSenderExtraction PackedInstance

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ)
  {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
  (physical : D.oracle.Address i) (logical : p.Keys i)
  (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

local notation "E" => NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
local notation "F" => NativeSenderExtraction.experiment p B D ports i fits Z Adv room cap physical logical v unit
local notation "noise" => fieldNoise p B i

noncomputable def lweAdvantage : ℝ :=
  SenderLWE.advantage noise ((E).reduction noise)

noncomputable def proofError : ℝ :=
  (F).protocol.sparseErrorAverage (F).receipt noise

noncomputable def extractionScore : ℝ :=
  (F).protocol.output noise .extracted

noncomputable def extractionLoss : ℝ :=
  SenderLWE.Replay.firstFlightLoss (p.q i) (p.rows i) (suffixBudget D i Z Adv cap) +
    lweAdvantage p B D ports i fits Z Adv room cap physical logical v unit +
    proofError p B D ports i fits Z Adv room cap physical logical v unit

/-- The selected-decryption game changes to the two-secret extraction
game with the false-acceptance mass of the concrete sparse observer. -/
theorem selected_extracted
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) :
    |(F).protocol.output noise .selected - extractionScore p B D ports i fits Z Adv room cap physical logical v unit| ≤
      proofError p B D ports i fits Z Adv room cap physical logical v unit :=
  (F).protocol.sparse_soundness_direct (F).receipt (F).receipt_eq noise
    ((F).normal_on_support noise (fieldNoise_supported p B i)) ((F).challenge_correct spacing)

/-- The actual corrupt-sender real execution reaches the extraction game
with two hidden-address writes, one independent-QROM LWE sample and one
adaptive soundness test on the jointly sampled oracle. -/
theorem native_to_extraction
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) :
    |(instanceAt p B D ports).realAccept i {0} Z Adv v -
      extractionScore p B D ports i fits Z Adv room cap physical logical v unit| ≤
      extractionLoss p B D ports i fits Z Adv room cap physical logical v unit := by
  have first := NativeSenderChoicePacked.native_raw_to_labelled p B D ports i fits Z Adv room cap physical logical v unit zCap aCap
  have eq : (E).labelledNormal noise = (F).protocol.output noise .selected :=
    labelled_eq p B D ports i fits Z Adv room cap physical logical v unit zCap aCap noise
  change |(instanceAt p B D ports).realAccept i {0} Z Adv v - (E).labelledNormal noise| ≤ _ at first
  rw [eq] at first
  exact (abs_sub_le _ ((F).protocol.output noise .selected) _).trans (add_le_add first
    (selected_extracted p B D ports i fits Z Adv room cap physical logical v unit spacing))

end EchoOT.InteractiveSender