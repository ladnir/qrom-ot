module

public import EchoOT.NativeImplementationReceiverController
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform

/-!
# Local tape choices of the packed corrupt-receiver simulator

Echoes and the two pairs of encryption coins are finite fair-bit fields.
The proof provider can supply an ordinary fair-bit implementation of its
declared simulation tape, with error charged once at initialization.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine PackedInstance Turing.MultiTapeTM Cslib.Probability PMF
open scoped ENNReal

section Packed

variable (p : Parameters) {Q V Proof PC SC : ℕ → Type} [∀ n, DecidableEq (Q n)]
  (B : Backend p Q V Proof PC SC)
attribute [local instance] Parameters.prime

structure ProofFair (setupCode : ∀ n, p.Matrix n ↪ Word) (simCode : ∀ n, SC n ↪ Word)
    (error : ℕ → NNReal) where
  count : ℕ → ℕ
  countTime : ComputableInPolyTime count encUnary encUnary
  sample : ∀ n, p.Matrix n → Bits (count n) → SC n
  sampleTime : ComputableInPolyTime
    (fun x : Σ n, p.Matrix n × Bits (count n) => (⟨x.1, sample x.1 x.2.1 x.2.2⟩ : Σ n, SC n))
    (ProofInterface.encodeIndexed fun n => encPair (setupCode n)
      ⟨List.ofFn, fun _ _ e => List.ofFn_inj.mp e⟩)
    (ProofInterface.encodeIndexed simCode)
  close : ∀ n A, CloseTo
    ((PMF.uniformOfFintype (Bits (count n))).map (sample n A))
    (B.proofSystem n A).simTape (error n)
  negligible : Cslib.Crypto.Negligible error

abbrev FairInputs (i count : ℕ) (matrix : p.Matrix i) :=
  Real.Branches (Bits (p.challenge i)) ×
    (Real.Branches (primitives p B i matrix).ChallengeCoins ×
      (Bits count × Real.Branches (primitives p B i matrix).MessageCoins))

variable {setupCode : ∀ n, p.Matrix n ↪ Word} {simCode : ∀ n, SC n ↪ Word}
  {error : ℕ → NNReal} (F : ProofFair p B setupCode simCode error)

def sampleTape (i : ℕ) (matrix : p.Matrix i) (bits : FairInputs p B i (F.count i) matrix) :
    Tape (primitives p B i matrix) (SC i) :=
  ⟨bits.1, bits.2.1, F.sample i matrix bits.2.2.1, bits.2.2.2⟩

/-- Initialize memory from the fresh-bit block on the first activation.
Subsequent activations carry this same tape in the private suffix. -/
def initialBefore {O : Oracle} (A : Controller O) (i : ℕ) (matrix : p.Matrix i)
    (bits : FairInputs p B i (F.count i) matrix) (incoming : Mail) (externalView : Word) :
    Before p B i :=
  { matrix := matrix
    tape := sampleTape p B F i matrix bits
    state := {left := A.activations.eval i, network := {}, phase := .environment}
    incoming := incoming
    externalView := externalView }

noncomputable def tapeLaw (i : ℕ) (matrix : p.Matrix i) :
    PMF (Tape (primitives p B i matrix) (SC i)) :=
  (PMF.uniformOfFintype (Real.Branches (Bits (p.challenge i)))).bind fun echoes =>
    (PMF.uniformOfFintype (Real.Branches (primitives p B i matrix).ChallengeCoins)).bind fun challenge =>
      (B.proofSystem i matrix).simTape.bind fun proof =>
        (PMF.uniformOfFintype (Real.Branches (primitives p B i matrix).MessageCoins)).map
          (fun coins => ⟨echoes,challenge,proof,coins⟩)

theorem sampleTape_close (i : ℕ) (matrix : p.Matrix i)
    (width : ℕ) (split : Bits width ≃ FairInputs p B i (F.count i) matrix) :
    CloseTo
      ((PMF.uniformOfFintype (Bits width)).map (sampleTape p B F i matrix ∘ split))
      (tapeLaw p B i matrix) (error i) := by
  rw [← PMF.map_comp, uniformOfFintype_map_equiv]
  unfold tapeLaw
  simp only [FairInputs, ← uniformOfFintype_prod, PMF.map_bind, PMF.map_comp]
  apply CloseTo.bind_right
  intro echoes _
  apply CloseTo.bind_right
  intro challenge _
  have proof := (F.close i matrix).bind_left
    (fun proof => (PMF.uniformOfFintype (Real.Branches (primitives p B i matrix).MessageCoins)).map
      (fun coins => (⟨echoes,challenge,proof,coins⟩ : Tape (primitives p B i matrix) (SC i))))
  simpa only [PMF.bind_map, Function.comp_def, sampleTape] using proof

end Packed
end EchoOT.NativeImplementation.Receiver
