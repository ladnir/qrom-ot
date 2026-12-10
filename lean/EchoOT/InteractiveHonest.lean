module

public import EchoOT.InteractiveSimulator
public import EchoOT.HonestSimulationNativeIdeal
public import EchoOT.NativeOracleSchedule
import all EchoOT.InteractiveSimulator
import all EchoOT.HonestSimulationNative
import all EchoOT.HonestSimulationPacked
import all EchoOT.HonestSimulationNativeIdeal
import all EchoOT.PackedInstance
import all EchoOT.LocalUC

/-! The honest-role transcript uses private independent draws, read-only
packet generation and the ideal status and release ports. -/

public section

namespace EchoOT.Interactive.Honest

open LocalUC ProofInterface PackedInstance PackedCodec HonestSimulation
  HonestSimulation.Packed SenderLWE Cslib.Quantum Cslib.Probability.PMF
open scoped Classical BigOperators
attribute [local instance] Parameters.prime

noncomputable section

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (proof : ∀ j, Format (Proof j)) (value : ∀ j, Format (V j))
variable [∀ j, Fintype (PC j)]
variable (i : ℕ) (pub : p.Matrix i)

abbrev world := PackedWorld p B D proof value

local instance packedGroup : AddCommGroup ((world p B D proof value).K i) := by
  change AddCommGroup (p.Keys i)
  infer_instance

local instance packedPublic : Fintype ((world p B D proof value).Public i) := by
  change Fintype (p.Matrix i)
  infer_instance

local instance packedTable : Fintype (D.oracle.Table i) :=
  letI := D.oracle.finite i
  inferInstance

def packets (H : D.oracle.Table i) (t : ReplicaTape p B i pub) :
    Packets (PrimitivesAt (world p B D proof value) i pub H) :=
  let Q := (world p B D proof value).routines i pub
  Role.retype Q H ((Role.packetReads Q t.2.1 t.1 t.2.2).run H)

/-- Draw separate labelled addresses, payload ciphertexts and a sender
tape for the public matrix. The private phase starts by waiting for the
functionality's readiness. -/
@[expose] def arm : Arm D.oracle i where
  State := Replica (primitives p B i pub).Message
  Tape := ReplicaTape p B i pub
  finite := finiteReplicaTape p B i pub
  draw := replicaLaw p B i pub
  initial := fun _ _ => Replica.ofReplay (.waiting none)
  endpoint := fun H t => replicaEndpoint (world p B D proof value) i pub H
    (packets p B D proof value i pub H t)
  side := fun H t => .ordinary (replicaEndpoint (world p B D proof value) i pub H
    (packets p B D proof value i pub H t))

set_option backward.isDefEq.respectTransparency false in
/-- Honest inputs go directly to the functionality and preserve the
simulator's private phase. The simulator tape is fixed before routing. -/
theorem input_route (H : D.oracle.Table i) (t : ReplicaTape p B i pub)
    (s : Replica (primitives p B i pub).Message) (j : Fin 2)
    (x : Ideal.Input (primitives p B i pub).Message) :
    ((arm p B D proof value i pub).endpoint H t).route s (.honestParty j x) =
      let (out, next) := Ideal.inputStep j x s.1
      (.party out, next, s.2) := by
  unfold arm replicaEndpoint withRoute replicaAt replicaRoute OracleRoutines.command
  dsimp only
  cases Ideal.inputStep j x s.1
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem network_route (H : D.oracle.Table i) (t : ReplicaTape p B i pub)
    (s : Replica (primitives p B i pub).Message)
    (q : Network.Query (primitives p B i pub)) :
    ((arm p B D proof value i pub).endpoint H t).route s (.network q) =
      let Q := (world p B D proof value).routines i pub
      let (reply,phase,next) := simulateNetwork (packets p B D proof value i pub H t) s.2
        (Q.realQuery H q) s.1
      (.network (Q.realReply H reply), next, phase) := by
  unfold arm replicaEndpoint withRoute replicaAt replicaRoute OracleRoutines.command
  dsimp only
  cases simulateNetwork (packets p B D proof value i pub H t) s.2
    (((world p B D proof value).routines i pub).realQuery H q) s.1 with
  | mk r tail =>
    cases tail
    rfl
omit [∀ j, Fintype (PC j)] in
/-- The wrapped wire reply uses the actual ideal backdoor plan.
The typed ideal port confines access to status and release. -/
theorem schedule_port (H : D.oracle.Table i) (t : ReplicaTape p B i pub)
    (s : Replica (primitives p B i pub).Message)
    (q : Network.Query (PrimitivesAt (world p B D proof value) i pub H)) :
    backdoorPlan (packets p B D proof value i pub H t) s.2 q s.1 =
      pure (simulateNetwork (packets p B D proof value i pub H t) s.2 q s.1) :=
  backdoorPlan_eq _ _ _ _

variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
variable (v : EuclideanSpace ℂ (Joint Z Adv i R))

set_option backward.isDefEq.respectTransparency false in
theorem arm_branch (H : D.oracle.Table i) (t : ReplicaTape p B i pub) :
    let M := (arm p B D proof value i pub).endpoint H t
    NativeVirtualPrelude.accept Z Adv M ((arm p B D proof value i pub).side H t)
      ((arm p B D proof value i pub).before H t)
      ((world p B D proof value).publicWord i ∅ pub)
      { endpoint := (arm p B D proof value i pub).initial H t
        table := H
        envLeft := Z.activations.eval i
        sideLeft := Adv.activations.eval i } v =
    idealReplicaScore p B D (ExactPorts p B D proof value) i Z Adv v pub H t.1 t.2.1 t.2.2 := by
  simp only [arm]
  rw [NativeVirtualPrelude.identity_eq, NativeVirtualCoupling.ordinary_accept]
  unfold packets
  rw [Role.packetReads_run]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem score (sender receiver : (j : ℕ) → p.Matrix j → Arm D.oracle j) :
    (Simulator.ofArms (world p B D proof value) (arm p B D proof value) sender receiver).score
      i .honest Z Adv v = replicaAccept p B D (ExactPorts p B D proof value) i Z Adv v := by
  unfold Simulator.score
  rw [setup_law]
  change average (uniformOfFintype (p.Matrix i)) (fun a =>
    average (D.oracle.sample i) ((Simulator.ofArms (world p B D proof value)
      (arm p B D proof value) sender receiver).atTable i .honest Z Adv v a)) = _
  rw [AdaptiveProof.average_uniform]
  apply congrArg (Finset.expect Finset.univ)
  funext a
  apply congrArg (average (D.oracle.sample i))
  funext H
  rw [← replicaLaw_score p B D proof value i Z Adv v a H]
  apply congrArg (average (replicaLaw p B i a))
  funext t
  exact arm_branch p B D proof value i a Z Adv v H t

variable [∀ j, Fintype (Q j)]

abbrev Complete (ε : ℝ) :=
  ∀ A k a b (x : (primitives p B i A).Challenge) (y : Real.Branches (primitives p B i A).ChallengeCoins),
    let mr := NativeOracleSchedule.mr D i
    let test := Completeness.test (Q := Q i) k a b x y mr (NativeOracleSchedule.proof D i) (Function.invFun mr)
    Experiment.completenessError (B.proofSystem i A) test.pre test.select ≤ ε

abbrev LWE (ε : ℝ) :=
  SenderLWE.advantage (fieldNoise p B i)
    (reduction p B D (ExactPorts p B D proof value) i Z Adv v) ≤ ε

def statisticalLoss (δ : ℚ) : ℝ :=
  2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
    2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)

omit [∀ j, Fintype (Q j)] in
theorem statisticalLoss_le (security : ℕ)
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i) :
    statisticalLoss p i ((2 : ℚ)^security)⁻¹ ≤
      2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * ((2 : ℚ)^security)⁻¹ +
        2 * (1 / (2 : ℝ)^(2 * security + 1)) := by
  unfold statisticalLoss
  gcongr
  exact KeyDensity.mean_badDensity_le security dimension

def loss (δ : ℚ) : ℝ :=
  (Fintype.card (p.Keys i) : ℝ)⁻¹ + failureMass p B D (ExactPorts p B D proof value) i +
  SenderLWE.advantage (fieldNoise p B i)
    (reduction p B D (ExactPorts p B D proof value) i Z Adv v) + statisticalLoss p i δ

set_option backward.isDefEq.respectTransparency false in
/-- The real honest interaction reaches the actual simulator arm.
The completeness term is the probability sum for the two legal
orientations. The LWE term is the advantage of one specific replay with
an independent local QROM and retained observer state. The read-script
realization is `HonestSimulation.Decision.Packed.glueReduction_eq`. -/
theorem real_ideal (sender receiver : (j : ℕ) → p.Matrix j → Arm D.oracle j)
    (δ : ℚ) (hδ : 0 ≤ δ) (unit : ‖v‖ = 1)
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) :
    |(world p B D proof value).realAccept i ∅ Z Adv v -
      (Simulator.ofArms (world p B D proof value) (arm p B D proof value) sender receiver).score
        i .honest Z Adv v| ≤ loss p B D proof value i Z Adv v δ := by
  let ports := ExactPorts p B D proof value
  rw [score]
  change |(PackedInstance.instanceAt p B D ports).realAccept i ∅ Z Adv v - _| ≤ _
  rw [realAccept_eq]
  have lweGap :
      |normalAccept p B D ports i Z Adv v - labelledAccept p B D ports i Z Adv v| =
      SenderLWE.advantage (fieldNoise p B i) (reduction p B D ports i Z Adv v) := by
    unfold SenderLWE.advantage
    rw [reduction_normal, reduction_uniform]
  calc
    _ ≤ |rawAccept p B D ports i Z Adv v - normalAccept p B D ports i Z Adv v| +
        |normalAccept p B D ports i Z Adv v - labelledAccept p B D ports i Z Adv v| +
        |labelledAccept p B D ports i Z Adv v - replicaAccept p B D ports i Z Adv v| :=
      (abs_sub_le _ (labelledAccept p B D ports i Z Adv v) _).trans
        (add_le_add (abs_sub_le _ (normalAccept p B D ports i Z Adv v) _) le_rfl)
    _ ≤ _ := by
      rw [lweGap]
      exact add_le_add (add_le_add (raw_normal_gap_with_failure p B D ports i Z Adv v spacing unit) le_rfl)
        (payload_gap p B D ports i Z Adv v δ hδ unit)

/-- Upper-bound the concrete loss using the exact honest completeness
tests and the exact one-sample LWE observer. -/
theorem loss_le (δ : ℚ) {εcmp εlwe : ℝ}
    (cmp : Complete p B D i εcmp) (lwe : LWE p B D proof value i Z Adv v εlwe) :
    loss p B D proof value i Z Adv v δ ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + 2 * εcmp + εlwe + statisticalLoss p i δ := by
  unfold loss
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) lwe) le_rfl
  exact failureMass_le_direct p B D (ExactPorts p B D proof value) i
    (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
    (Function.invFun (NativeOracleSchedule.mr D i)) cmp
    (Function.leftInverse_invFun (NativeOracleSchedule.mr D i).injective)

end

end EchoOT.Interactive.Honest