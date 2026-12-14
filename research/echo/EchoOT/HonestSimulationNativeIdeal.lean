module

public import EchoOT.HonestSimulationNativeBound
public import EchoOT.NativePrivateSeedStartup
public import EchoOT.NativeExperimentLaw
import all EchoOT.HonestSimulationPacked
import all EchoOT.LocalUC
import all EchoOT.NativeExperimentLaw

/-! The canonical honest ideal experiment uses a single physical simulator.
The verified branch relation at initialization and at native port calls
identifies it with the packed transcript replica. A statistical sampler
error is charged once against the specified replica tape distribution. -/

public section

namespace EchoOT.HonestSimulation.Packed

open LocalUC NativeReplay NativeReference NativePrivateSeed NativeVirtualCoupling
open NativeReplayScheduler Cslib.Quantum SenderLWE
open HonestSimulation.Role PackedInstance PackedCodec ProofInterface
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical NNReal
attribute [local instance] Parameters.prime

noncomputable section

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable [∀ j, DecidableEq (Q j)] [∀ j, Fintype (PC j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (proof : ∀ j, Format (Proof j)) (value : ∀ j, Format (V j))
variable (i : ℕ)

abbrev ExactPorts := PackedPorts.ports p B D proof value
abbrev PackedWorld := instanceAt p B D (ExactPorts p B D proof value)

abbrev ReplicaTape (a : p.Matrix i) := Real.SenderTape (primitives p B i a) ×
  Real.Branches (p.Keys i) × Real.Branches (CipherAt p i)

instance finiteReplicaTape (a : p.Matrix i) : Fintype (ReplicaTape p B i a) :=
  letI := finiteSender p B i a
  inferInstanceAs (Fintype (Real.SenderTape (primitives p B i a) ×
    Real.Branches (p.Keys i) × Real.Branches (CipherAt p i)))

local instance nativeFiniteSender (a : p.Matrix i) : Fintype (Real.SenderTape (primitives p B i a)) :=
  finiteSender p B i a

def replicaLaw (a : p.Matrix i) : PMF (ReplicaTape p B i a) :=
  (senderTape p B i a).eval.bind fun σ =>
    (uniformOfFintype (Real.Branches (p.Keys i))).bind fun t =>
      (uniformOfFintype (Real.Branches (CipherAt p i))).map fun c => (σ,t,c)

variable (Z Adv S : Controller D.oracle) {R : Type} [Fintype R]
variable (room : Adv.workspace i ≤ S.workspace i)
variable (v : World Z Adv (R := R) i) (a : p.Matrix i) (H : D.oracle.Table i)

local instance packedGroup : AddCommGroup ((PackedWorld p B D proof value).K i) := by
  change AddCommGroup (p.Keys i)
  infer_instance

abbrev replicaGame (t : ReplicaTape p B i a) :=
  replicaEndpoint (PackedWorld p B D proof value) i a H
    (simulatorPackets t.2.1 (fromSender p B D (ExactPorts p B D proof value) i a H t.1) t.2.2)

abbrev idealGame := (PackedWorld p B D proof value).ideal i ∅ a

abbrev publicHeader := (PackedWorld p B D proof value).publicWord i ∅ a

abbrev logicalStart : Cursor D.oracle i (Replica (primitives p B i a).Message) :=
  cursorMap Replica.ofReplay (initialReplay p B D (ExactPorts p B D proof value) i Z Adv a H)

abbrev physicalStart : Cursor D.oracle i (Ideal.State (primitives p B i a).Message) :=
  { endpoint := Ideal.initial _ ∅
    table := H
    envLeft := Z.activations.eval i
    sideLeft := S.activations.eval i }

variable (law : PMF (ReplicaTape p B i a))

/-- Every field is about an actual retained register, port output, or
live cursor. The only probabilities in the contract are the private tape
weights used in the sampler's individual projected residuals. -/
structure Installation where
  read : S.Memory i → ReplicaTape p B i a
  retained : Retained (R := R) Z S read (idealGame p B D proof value i a) (publicHeader p B D proof value i a)
  run : ∀ t, Coupling Z Adv S (R := R) (replicaGame p B D proof value i a H t)
    (idealGame p B D proof value i a) (.ordinary (replicaGame p B D proof value i a H t))
    (publicHeader p B D proof value i a)
  startup : Startup Z Adv S read (idealGame p B D proof value i a)
    (replicaGame p B D proof value i a H)
    (fun t => .ordinary (replicaGame p B D proof value i a H t))
    (publicHeader p B D proof value i a) law retained run
  initial : startup.related (fun _ => logicalStart p B D proof value i Z Adv a H) v
    (physicalStart p B D i Z S a H) (padAuxiliary Z Adv S room v)

set_option backward.isDefEq.respectTransparency false in
theorem Installation.accept_eq
    (boot : Installation p B D proof value i Z Adv S room v a H law) :
    accept Z S (idealGame p B D proof value i a) (publicHeader p B D proof value i a)
      (physicalStart p B D i Z S a H) (padAuxiliary Z Adv S room v) =
    ProofInterface.average law (fun t => idealReplicaScore p B D (ExactPorts p B D proof value) i Z Adv v a H t.1 t.2.1 t.2.2) := by
  have same := Startup.accept_eq Z Adv S boot.read (idealGame p B D proof value i a)
    (replicaGame p B D proof value i a H)
    (fun t => .ordinary (replicaGame p B D proof value i a H t))
    (publicHeader p B D proof value i a) law boot.retained boot.run boot.startup
    (fun _ => logicalStart p B D proof value i Z Adv a H) v
    (physicalStart p B D i Z S a H) (padAuxiliary Z Adv S room v) boot.initial
  rw [← same]
  apply congrArg (ProofInterface.average law)
  funext t
  exact ordinary_accept Z Adv (publicHeader p B D proof value i a)
    (replicaGame p B D proof value i a H t) (logicalStart p B D proof value i Z Adv a H) v

theorem replicaLaw_score :
    ProofInterface.average (replicaLaw p B i a)
        (fun t => idealReplicaScore p B D (ExactPorts p B D proof value) i Z Adv v a H t.1 t.2.1 t.2.2) =
      ProofInterface.average (senderTape p B i a).eval (fun σ =>
        𝔼 t : Real.Branches (p.Keys i), ProofInterface.average (uniformOfFintype (Real.Branches (CipherAt p i)))
          (idealReplicaScore p B D (ExactPorts p B D proof value) i Z Adv v a H σ t)) := by
  unfold replicaLaw
  rw [AdaptiveProof.average_bind]
  simp only [AdaptiveProof.average_bind, AdaptiveProof.average_map, AdaptiveProof.average_uniform]

local instance idealTableFinite : Fintype (D.oracle.Table i) :=
  letI := D.oracle.finite i
  inferInstance

variable (draw : ∀ a, PMF (ReplicaTape p B i a))

set_option backward.isDefEq.respectTransparency false in
theorem ideal_eq_sampled
    (boot : ∀ a H, Installation p B D proof value i Z Adv S room v a H (draw a)) :
    (PackedWorld p B D proof value).idealAccept i ∅ Z S (padAuxiliary Z Adv S room v) =
      𝔼 a : p.Matrix i, ProofInterface.average (D.oracle.sample i) fun H =>
        ProofInterface.average (draw a) fun t =>
          idealReplicaScore p B D (ExactPorts p B D proof value) i Z Adv v a H t.1 t.2.1 t.2.2 := by
  let G (a : p.Matrix i) (H : D.oracle.Table i) (t : ReplicaTape p B i a) :=
    idealReplicaScore p B D (ExactPorts p B D proof value) i Z Adv v a H t.1 t.2.1 t.2.2
  let f (a : p.Matrix i) (H : D.oracle.Table i)  := ProofInterface.average (draw a) (G a H)
  have positive (a : p.Matrix i) (H : D.oracle.Table i) (t : ReplicaTape p B i a) :
      0 ≤ G a H t := (accept_bounds Z Adv (replicaGame p B D proof value i a H t)
        (publicHeader p B D proof value i a) (logicalStart p B D proof value i Z Adv a H) v).1
  have rows (a : p.Matrix i) : 0 ≤ ProofInterface.average (D.oracle.sample i) (f a) :=
    NativeExperimentLaw.nonnegative _ (fun H => NativeExperimentLaw.nonnegative _ (positive a H))
  unfold LocalUC.Instance.idealAccept
  rw [setup_law]
  change (LocalUC.Instance.average (uniformOfFintype (p.Matrix i)) (fun a =>
    LocalUC.Instance.average (D.oracle.sample i) (fun H =>
      ENNReal.ofReal (accept Z S (idealGame p B D proof value i a) (publicHeader p B D proof value i a)
        (physicalStart p B D i Z S a H) (padAuxiliary Z Adv S room v))))).toReal = _
  simp_rw [fun a H => Installation.accept_eq p B D proof value i Z Adv S room v a H (draw a) (boot a H)]
  change (LocalUC.Instance.average (uniformOfFintype (p.Matrix i)) (fun a =>
    LocalUC.Instance.average (D.oracle.sample i) (fun H => ENNReal.ofReal (f a H)))).toReal = _
  simp_rw [fun a => NativeExperimentLaw.ofReal_average (D.oracle.sample i) (f a)
    (fun H => NativeExperimentLaw.nonnegative _ (positive a H))]
  rw [NativeExperimentLaw.ofReal_average _ _ rows, ENNReal.toReal_ofReal,
    AdaptiveProof.average_uniform]
  exact NativeExperimentLaw.nonnegative _ rows

set_option backward.isDefEq.respectTransparency false in
/-- The actual native ideal endpoint is within one sampler error of the
specified packed replica. The layout hypotheses are local and allow a
dyadic native tape approximation of odd-cardinality key laws. -/
theorem replica_to_ideal
    (boot : ∀ a H, Installation p B D proof value i Z Adv S room v a H (draw a))
    (ε : ℝ≥0) (close : ∀ a, Cslib.Probability.CloseTo (draw a) (replicaLaw p B i a) ε)
    (unit : ‖v‖ = 1) :
    |replicaAccept p B D (ExactPorts p B D proof value) i Z Adv v -
      (PackedWorld p B D proof value).idealAccept i ∅ Z S (padAuxiliary Z Adv S room v)| ≤ ε := by
  rw [ideal_eq_sampled p B D proof value i Z Adv S room v draw boot, replicaAccept]
  simp_rw [← replicaLaw_score p B D proof value i Z Adv v]
  simp only [← AdaptiveProof.average_uniform]
  apply average_gap_le
  intro a
  apply average_gap_le
  intro H
  apply average_close (close a).symm
  · intro t
    exact (accept_bounds Z Adv (replicaGame p B D proof value i a H t)
      (publicHeader p B D proof value i a) (logicalStart p B D proof value i Z Adv a H) v).1
  · intro t
    change accept Z Adv (replicaGame p B D proof value i a H t)
      (publicHeader p B D proof value i a) (logicalStart p B D proof value i Z Adv a H) v ≤ 1
    simpa only [unit, one_pow] using (accept_bounds Z Adv (replicaGame p B D proof value i a H t)
      (publicHeader p B D proof value i a) (logicalStart p B D proof value i Z Adv a H) v).2
section Bound

variable [∀ j, Fintype (Q j)] [∀ j, Fintype (SC j)]
variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (actors : Room Z Adv i W)
variable (scratch : D.oracle.Address i)
variable (decode : ∀ a : D.oracle.Address i, BitVec (D.oracle.answerWidth i) → D.oracle.Value i a)
variable (idleRead : Decision.Token D.oracle i (D.oracle.answerWidth i)) (idleActor : Bits W)
variable (capRead capActor : ℕ)

/-- A finite canonical native real/ideal bound for honest parties. Proof
and LWE admission, sampler implementation and physical installation remain
separate local obligations. Every endpoint uses the actual side and
environment controller clocks, including before the simulator first runs. -/
theorem honest_native_bound
    (profile : NativeUniformResources.Profile)
    {εcmp εsnd εzk εlwe : ℝ} {proverError : ℕ → ℝ≥0}
    (secure : ∀ A, Satisfies (relation (primitives p B i A)) (B.proofSystem i A)
      (PackedPorts.proofObservers p B D proof i A profile) εcmp εsnd εzk)
    (restoreKey : BitVec (D i).answerWidth → p.Keys i)
    (roundtrip : ∀ k, restoreKey ((NativeOracleSchedule.mr D i) k) = k)
    (complete : ∀ A k a b
      (x : (primitives p B i A).Challenge) (y : Real.Branches (primitives p B i A).ChallengeCoins),
      (PackedPorts.proofObservers p B D proof i A profile).completeness
        (Completeness.test (Q := Q i) k a b x y (NativeOracleSchedule.mr D i)
          (NativeOracleSchedule.proof D i) restoreKey))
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
    (localCorrect : ∀ A k H, Decision.Packed.LocalReplay p B D (ExactPorts p B D proof value) i Z Adv v
      fits actors scratch decode idleRead idleActor capRead capActor plan A k H
      (Decision.Packed.sampledTapeLaw p B i (sampler.sampled i) precision A))
    (boot : ∀ a H, Installation p B D proof value i Z Adv S room v a H (draw a))
    (εsim : ℝ≥0) (close : ∀ a, Cslib.Probability.CloseTo (draw a) (replicaLaw p B i a) εsim)
    (unit : ‖v‖ = 1) (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (δ : ℚ) (δnonnegative : 0 ≤ δ) :
    |(PackedWorld p B D proof value).realAccept i ∅ Z Adv v -
      (PackedWorld p B D proof value).idealAccept i ∅ Z S (padAuxiliary Z Adv S room v)| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + 2 * εcmp +
      (εlwe + 2 * ((proverError i : ℝ) + ((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0))) +
      (2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
        2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)) + εsim := by
  have real := honest_native_to_replica p B D proof value i Z Adv v fits actors scratch decode
    idleRead idleActor capRead capActor profile secure restoreKey roundtrip complete tapeCode sampler precision
    plan family body inputFits lwe faithful localCorrect unit spacing δ δnonnegative
  have ideal := replica_to_ideal p B D proof value i Z Adv S room v draw boot εsim close unit
  exact (abs_sub_le _ (replicaAccept p B D (ExactPorts p B D proof value) i Z Adv v) _).trans
    (add_le_add real ideal)

end Bound
end

end EchoOT.HonestSimulation.Packed

