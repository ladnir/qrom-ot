module

public import EchoOT.HonestSimulationDecisionWitness
public import EchoOT.NativePackedProofResources
public import EchoOT.NativePackedSamplerCode
public import EchoOT.NativeOracleSchedule
public import EchoOT.HonestSimulationRoleCoupling
import all EchoOT.HonestSimulationDecisionWitness

/-! The honest-case cryptographic bound with the ordinary one-sample
decision plan and the concrete packed native proof class. -/

public section

namespace EchoOT.HonestSimulation.Packed

open LocalUC NativeReplay NativeReplayScheduler NativeReplaySignature NativeReplayTimeline
open PackedInstance PackedCodec ProofInterface SenderLWE Cslib.Quantum
open scoped BigOperators Classical NNReal
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
variable [∀ j, Fintype (PC j)] [∀ j, Fintype (SC j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (proof : ∀ j, Format (Proof j)) (value : ∀ j, Format (V j))
variable (i : ℕ) (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
variable (ψ : World Z Adv (R := R) i)
variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (room : Room Z Adv i W)
variable (scratch : D.oracle.Address i)
variable (decode : ∀ a : D.oracle.Address i, BitVec (D.oracle.answerWidth i) → D.oracle.Value i a)
variable (idleRead : Decision.Token D.oracle i (D.oracle.answerWidth i)) (idleActor : Bits W)
variable (capRead capActor : ℕ)

/-- The only statistical approximation to the prover-coins law is the
error of the supplied native uniform sampler. LWE uses a fixed descriptor
family and public input code. The local replay requirement concerns gate
placement and branch residuals, with no premise about the LWE advantage. -/
theorem honest_native_to_replica
    (profile : NativeUniformResources.Profile)
    {εcmp εsnd εzk εlwe : ℝ} {proverError : ℕ → ℝ≥0}
    (secure : ∀ A, Satisfies (relation (primitives p B i A)) (B.proofSystem i A)
      (PackedPorts.proofObservers p B D proof i A profile) εcmp εsnd εzk)
    (restoreKey : BitVec (D i).answerWidth → p.Keys i)
    (roundtrip : ∀ k, restoreKey ((NativeOracleSchedule.mr D i) k) = k)
    (complete : ∀ A k a b
      (x : (primitives p B i A).Challenge) (y : Real.Branches (primitives p B i A).ChallengeCoins),
      (PackedPorts.proofObservers p B D proof i A profile).completeness
        (Completeness.test (Q := Q i) k a b x y (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i) restoreKey))
    (tapeCode : ∀ j, PC j ↪ Word)
    (sampler : UniformTape (NativeImplementation.setupSamplerCode p) tapeCode
      (fun j A => (B.proofSystem j A).proverTape) proverError)
    (precision : ℕ) (plan : Decision.Packed.NativePlan p D i)
    (family : NativeUniformResources.DecisionFamily D.oracle profile)
    (body : family.test i = plan.test)
    (inputFits : Decision.Packed.challengeLength p i ≤ profile.input.eval i)
    (lwe : DecisionWithin D.oracle i (Decision.Packed.challengeCode p i) (fieldNoise p B i)
      (profile.input.eval i) (profile.at i) εlwe)
    (faithful : ∀ (a : D.oracle.Address i) (y : D.oracle.Value i a),
      decode a (CircuitSchedule.responseEquiv _ (D.oracle.encode i a y)) = y)
    (localCorrect : ∀ A k H, Decision.Packed.LocalReplay p B D (PackedPorts.ports p B D proof value) i Z Adv ψ fits room scratch decode
      idleRead idleActor capRead capActor plan A k H
      (Decision.Packed.sampledTapeLaw p B i (sampler.sampled i) precision A))
    (unit : ‖ψ‖ = 1) (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (δ : ℚ) (δnonnegative : 0 ≤ δ) :
    |(instanceAt p B D (PackedPorts.ports p B D proof value)).realAccept i ∅ Z Adv ψ - replicaAccept p B D (PackedPorts.ports p B D proof value) i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + 2 * εcmp +
      (εlwe + 2 * ((proverError i : ℝ) + ((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0))) +
      (2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
        2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)) := by
  have cost := family.nativeWithin i (Decision.Packed.challengeCode p i) (fun c => (Decision.Packed.challengeCode_within p i c).trans inputFits)
  have implementation := Decision.Packed.NativePlan.implementationError p B D (PackedPorts.ports p B D proof value) i Z Adv ψ fits room
    scratch decode idleRead idleActor capRead capActor plan (sampler.sampled i) precision
    (fun A => (sampler.close i A).symm) faithful unit localCorrect
  rw [body] at cost
  exact honest_to_replica_adaptive_within p B D (PackedPorts.ports p B D proof value) i Z Adv ψ (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i) restoreKey
    (fun A => PackedPorts.proofObservers p B D proof i A profile) secure complete δ δnonnegative unit
    spacing roundtrip (Decision.Packed.challengeCode p i) (profile.input.eval i) (profile.at i) lwe plan.test cost implementation

end EchoOT.HonestSimulation.Packed

