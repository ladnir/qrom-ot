module

public import EchoOT.HonestSimulationDecisionTimeline
public import EchoOT.PackedSampling
import all EchoOT.HonestSimulationPacked
import all EchoOT.NativeReplaySignature

/-!
# Private sampling for the scheduled honest LWE test

The LWE challenge and the immutable oracle are external inputs. The observer
draws its own sender tape and opposite address. Only the prover tape and
opposite address may need approximate sampling. Their statistical errors add
at each challenge, before applying the LWE hypothesis.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Packed

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeReplaySignature PackedInstance SenderLWE
open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open ProofInterface (average average_close average_gap_le)
open AdaptiveProof (average_bind average_map average_uniform)
open scoped ENNReal NNReal Classical

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
attribute [local instance] Parameters.prime
variable (B : Backend p Q V Proof PC SC) (i : ℕ)

abbrev PrivateTape (A : p.Matrix i) :=
  Real.SenderTape (primitives p B i A) × p.Keys i

/-- Keep all fair-bit coins exact. Use the indicated laws for the proof
provider's tape and the opposite address. -/
@[expose] noncomputable def drawPrivate (A : p.Matrix i) (coins : PMF (PC i))
    (opposite : PMF (p.Keys i)) : PMF (PrivateTape p B i A) :=
  (uniformOfFintype (PackedRegev.Bits (p.challenge i))).bind fun challenge =>
    (uniformOfFintype (Real.Branches (primitives p B i A).ChallengeCoins)).bind fun encryption =>
      coins.bind fun prover =>
        (uniformOfFintype (Real.Branches (primitives p B i A).MessageCoins)).bind fun payload =>
          opposite.map fun a => (⟨challenge,encryption,prover,payload⟩,a)

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem drawPrivate_exact (A : p.Matrix i) :
    drawPrivate p B i A (B.proofSystem i A).proverTape (uniformOfFintype (p.Keys i)) =
      (senderTape p B i A).eval.bind
        (fun σ => (uniformOfFintype (p.Keys i)).map (σ, ·)) := by
  simp only [drawPrivate, senderTape, eval_bind, eval_uniform, eval_pure, PMF.bind_bind,
    PMF.pure_bind, B.prover_law]

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem drawPrivate_close (A : p.Matrix i) (coins : PMF (PC i))
    (opposite : PMF (p.Keys i)) {εp εa : ℝ≥0}
    (hc : CloseTo (B.proofSystem i A).proverTape coins εp)
    (ha : CloseTo (uniformOfFintype (p.Keys i)) opposite εa) :
    CloseTo
      (drawPrivate p B i A (B.proofSystem i A).proverTape (uniformOfFintype (p.Keys i)))
      (drawPrivate p B i A coins opposite) ((εp + εa : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_add]
  unfold drawPrivate
  apply CloseTo.bind_right
  intro challenge _
  apply CloseTo.bind_right
  intro enc _
  apply hc.bind
  intro prover _
  apply CloseTo.bind_right
  intro payload _
  exact ha.map _

variable (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
variable (ψ : NativeReplay.World Z Adv (R := R) i)
variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (room : Room Z Adv i W) (scratch : D.oracle.Address i)
variable (decode : ∀ a : D.oracle.Address i, BitVec (D.oracle.answerWidth i) → D.oracle.Value i a)
variable [∀ i, Fintype (PC i)]

/-- Evaluate the same staged observer after changing only its private tape law. -/
@[expose] noncomputable def sampledReduction
    (privateLaw : ∀ A, PMF (PrivateTape p B i A))
    (c : Challenge (p.q i) (p.rows i) (p.dim i)) : ℝ :=
  let _ := HonestSimulation.Packed.tableFinite p D i
  let (A,k) := c
  let _ := HonestSimulation.Packed.finiteSender p B i A
  average (D.oracle.sample i) fun H =>
    average (privateLaw A) fun (σ,a) =>
      glueScore (instanceAt p B D ports) A k a σ (fun _ => false)
        fits Z Adv room scratch decode H ψ

theorem sampledReduction_exact :
    sampledReduction p B i D ports Z Adv ψ fits room scratch decode
      (fun A => drawPrivate p B i A (B.proofSystem i A).proverTape (uniformOfFintype (p.Keys i))) =
      glueReduction p B D ports i Z Adv ψ fits room scratch decode := by
  funext c
  rcases c with ⟨A,k⟩
  unfold sampledReduction glueReduction
  let _ := HonestSimulation.Packed.finiteSender p B i A
  simp only [drawPrivate_exact]
  congr 1
  funext H
  rw [average_bind]
  congr 1
  funext σ
  rw [average_map, average_uniform]

theorem sampledReduction_close
    (coins : p.Matrix i → PMF (PC i)) (opposite : PMF (p.Keys i)) {εp εa : ℝ≥0}
    (hc : ∀ A, CloseTo (B.proofSystem i A).proverTape (coins A) εp)
    (ha : CloseTo (uniformOfFintype (p.Keys i)) opposite εa)
    (faithful : ∀ (x : D.oracle.Address i) (y : D.oracle.Value i x),
      decode x (CircuitSchedule.responseEquiv _ (D.oracle.encode i x y)) = y)
    (unit : ‖ψ‖ = 1)
    (c : Challenge (p.q i) (p.rows i) (p.dim i)) :
    |HonestSimulation.Packed.reduction p B D ports i Z Adv ψ c -
      sampledReduction p B i D ports Z Adv ψ fits room scratch decode
        (fun A => drawPrivate p B i A (coins A) opposite) c| ≤ (εp : ℝ) + (εa : ℝ) := by
  rw [← glueReduction_eq p B D ports i Z Adv ψ fits room scratch decode faithful,
    ← sampledReduction_exact p B i D ports Z Adv ψ fits room scratch decode]
  rcases c with ⟨A,k⟩
  unfold sampledReduction
  let _ := HonestSimulation.Packed.tableFinite p D i
  let _ := HonestSimulation.Packed.finiteSender p B i A
  dsimp only
  apply average_gap_le
  intro H
  have bound (seed : PrivateTape p B i A) :
      0 ≤ glueScore (instanceAt p B D ports) A k seed.2 seed.1 (fun _ => false)
        fits Z Adv room scratch decode H ψ ∧
      glueScore (instanceAt p B D ports) A k seed.2 seed.1 (fun _ => false)
        fits Z Adv room scratch decode H ψ ≤ 1 := by
    rw [glueScore_fromTarget p B D ports i Z Adv ψ fits room scratch decode A H seed.1 k seed.2]
    · unfold HonestSimulation.Packed.fromTarget HonestSimulation.Packed.addressedScore
      have b := accept_bounds (Z := Z) (A := Adv)
        (packetEndpoint (instanceAt p B D ports) i A H
          (fun state => HonestSimulation.Packed.realPacketBuilder p B D ports i A H seed.1
            (addressesFrom (PrimitivesAt (instanceAt p B D ports) i A H).H
              (state.choice.getD false) k seed.2) state))
        ((instanceAt p B D ports).publicWord i ∅ A)
        (HonestSimulation.Packed.initialReplay p B D ports i Z Adv A H) ψ
      simpa only [unit, one_pow] using b
    · intro x
      exact faithful x (H x)
  have error := average_close (drawPrivate_close p B i A (coins A) opposite (hc A) ha)
    _ (fun seed => (bound seed).1) (fun seed => (bound seed).2)
  exact error.trans_eq (NNReal.coe_add εp εa)


/-- Bound the opposite-address sampler using the native bounded fair-bit
sampler for field coordinates. The provider's proof-tape sampler is charged
once per observer invocation. -/
theorem sampledReduction_field
    (coins : ∀ _ : p.Matrix i, PMF (PC i)) {εp : ℝ≥0} (precision : ℕ)
    (hc : ∀ A, CloseTo (B.proofSystem i A).proverTape (coins A) εp)
    (faithful : ∀ (x : D.oracle.Address i) (y : D.oracle.Value i x),
      decode x (CircuitSchedule.responseEquiv _ (D.oracle.encode i x y)) = y)
    (unit : ‖ψ‖ = 1) (c : Challenge (p.q i) (p.rows i) (p.dim i)) :
    |HonestSimulation.Packed.reduction p B D ports i Z Adv ψ c -
      sampledReduction p B i D ports Z Adv ψ fits room scratch decode
        (fun A => drawPrivate p B i A (coins A)
          (PackedSampling.fieldVector (p.q i) (p.rows i) precision).eval) c| ≤
      (εp : ℝ) + ((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0) := by
  have two : (2 : ℝ≥0) ^ precision ≠ 0 := pow_ne_zero _ (by norm_num)
  have address : CloseTo (uniformOfFintype (p.Keys i))
      (PackedSampling.fieldVector (p.q i) (p.rows i) precision).eval
        (((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two, ENNReal.coe_natCast, ENNReal.coe_pow]
    norm_num
    exact PackedSampling.fieldVector_close (p.q i) (p.rows i) precision
  exact sampledReduction_close p B i D ports Z Adv ψ fits room scratch decode
    coins _ hc address faithful unit c


/-- Compare a native implementation at each live oracle before taking the
oracle expectation. A circuit can establish this equation by retaining its
coins and copied outcomes and restricting its final readout to these branches. -/
theorem sampledReduction_nativeScore
    (privateLaw : ∀ A, PMF (PrivateTape p B i A))
    (encode : Challenge (p.q i) (p.rows i) (p.dim i) ↪ List Bool)
    (test : NativeTest D.oracle i)
    (compiled : ∀ (A : p.Matrix i) (k : p.Keys i) (H : D.oracle.Table i),
      let _ := HonestSimulation.Packed.finiteSender p B i A
      ((test.output (encode (A,k)) H) true).toReal =
        average (privateLaw A) fun (σ,a) =>
          glueScore (instanceAt p B D ports) A k a σ (fun _ => false)
            fits Z Adv room scratch decode H ψ) :
    test.score encode = sampledReduction p B i D ports Z Adv ψ fits room scratch decode privateLaw := by
  funext c
  rcases c with ⟨A,k⟩
  unfold NativeTest.score sampledReduction
  congr 1
  funext H
  exact compiled A k H

open Cslib.Quantum in
/-- The same native circuit is used for both LWE distributions. Once the
per-oracle implementation and the concrete width/gate/query budget are
established, only the two private-sampler errors enter the LWE comparison. -/
theorem reduction_within_of_compiled
    (coins : p.Matrix i → PMF (PC i)) {εp : ℝ≥0} (precision : ℕ)
    (hc : ∀ A, CloseTo (B.proofSystem i A).proverTape (coins A) εp)
    (faithful : ∀ (x : D.oracle.Address i) (y : D.oracle.Value i x),
      decode x (CircuitSchedule.responseEquiv _ (D.oracle.encode i x y)) = y)
    (unit : ‖ψ‖ = 1)
    (encode : Challenge (p.q i) (p.rows i) (p.dim i) ↪ List Bool)
    (inputLength : ℕ) (budget : OracleCircuit.Resources) {εlwe : ℝ}
    (secure : DecisionWithin D.oracle i encode (fieldNoise p B i) inputLength budget εlwe)
    (test : NativeTest D.oracle i) (cost : test.within encode inputLength budget)
    (compiled : ∀ (A : p.Matrix i) (k : p.Keys i) (H : D.oracle.Table i),
      let _ := HonestSimulation.Packed.finiteSender p B i A
      ((test.output (encode (A,k)) H) true).toReal =
        average (drawPrivate p B i A (coins A)
          (PackedSampling.fieldVector (p.q i) (p.rows i) precision).eval) fun (σ,a) =>
          glueScore (instanceAt p B D ports) A k a σ (fun _ => false)
            fits Z Adv room scratch decode H ψ) :
    SenderLWE.advantage (fieldNoise p B i) (HonestSimulation.Packed.reduction p B D ports i Z Adv ψ) ≤
      εlwe + 2 * ((εp : ℝ) + ((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0)) := by
  have score := sampledReduction_nativeScore p B i D ports Z Adv ψ fits room scratch decode _ encode test compiled
  apply HonestSimulation.Packed.reduction_within p B D ports i Z Adv ψ encode inputLength budget secure test cost
  rw [score]
  exact sampledReduction_field p B i D ports Z Adv ψ fits room scratch decode coins precision hc faithful unit

end EchoOT.HonestSimulation.Decision.Packed
