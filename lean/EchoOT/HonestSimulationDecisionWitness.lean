module

public import EchoOT.HonestSimulationDecisionLocalMatch
public import EchoOT.HonestSimulationDecisionPorts
import all EchoOT.HonestSimulationDecisionSampling
import all EchoOT.HonestSimulationDecisionHistory
import all EchoOT.HonestSimulationDecisionSeedTrace
import all EchoOT.HonestSimulationPacked

/-!
# Ordinary one-sample witness for locally compiled honest replay

The compiler appends native instructions to the input-state preparation.
The local certificate records the prepared tape amplitudes and the maps of
each subsequent adaptive operation. The decision score and its sampler
loss are derived from those records.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Packed

open LocalUC NativeReplay NativeReplayScheduler NativeReplaySignature
open NativeReplayTimeline NativeReplayFlatten PackedInstance SenderLWE Turing.MultiTapeTM
open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators Classical NNReal

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
attribute [local instance] Parameters.prime
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) [∀ i, Fintype (PC i)]
variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
variable (ψ : World Z Adv (R := R) i)
variable {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (room : Room Z Adv i W)
variable (scratch : D.oracle.Address i)
variable (decode : ∀ a : D.oracle.Address i, BitVec (D.oracle.answerWidth i) → D.oracle.Value i a)
variable (idleRead : Token D.oracle i (D.oracle.answerWidth i)) (idleActor : Bits W)
variable (capRead capActor : ℕ)

local notation "I" => instanceAt p B D ports

/-- Native instructions need a uniform generator, shared oracle width,
and one actual normalized input state. These are used unchanged on both
challenge laws. -/
structure NativePlan where
  prep : NativeTest D.oracle i
  count : OracleInputSize → ℕ
  codes : OracleInputSize → ℕ → OracleCircuit
  countTime : ComputableInPolyTime count encOracleInputSize encUnary
  codesTime : ComputableInPolyTime (fun x : OracleInputSize × ℕ => codes x.1 x.2)
    (encPair encOracleInputSize encUnary) (encList encOracleGateCode)
  valid : ∀ n l j, j < count ⟨n,l⟩ → ∀ g ∈ codes ⟨n,l⟩ j,
    g.WellFormed (prep.circuit.description n l).queryWidth
      (prep.circuit.description n l).responseWidth (prep.circuit.description n l).width

abbrev NativePlan.test (P : NativePlan p D i) : NativeTest D.oracle i :=
  withSlotsTest P.prep P.count P.codes P.countTime P.codesTime P.valid

variable (plan : NativePlan p D i)

omit [∀ i, DecidableEq (Q i)] in
/-- Charge the preparation once and a bounded number of native time slots.
The resulting test remains within the canonical challenge input cap. -/
theorem NativePlan.within_slotBudget (pre slot : OracleCircuit.Resources) (slots : ℕ)
    (countCap : ∀ len ≤ challengeLength p i, plan.count ⟨i,len⟩ ≤ slots)
    (prepareCap : ∀ len ≤ challengeLength p i, let F := plan.prep.circuit.description i len
      F.instructions.Within F.width pre)
    (roundCap : ∀ len ≤ challengeLength p i, ∀ j < plan.count ⟨i,len⟩,
      (plan.codes ⟨i,len⟩ j).Within (plan.prep.circuit.description i len).width slot) :
    (plan.test).within (challengeCode p i) (challengeLength p i)
      ⟨pre.qubits, pre.gates + slots * slot.gates, pre.queries + slots * slot.queries⟩ := by
  refine ⟨challengeCode_within p i, ?_⟩
  intro len lenCap
  have fit := withSlots_within plan.prep.circuit plan.count plan.codes plan.countTime plan.codesTime
    plan.valid i len pre slot (prepareCap len lenCap) (roundCap len lenCap)
  exact ⟨fit.1, fit.2.1.trans <| Nat.add_le_add_left
    (Nat.mul_le_mul_right slot.gates (countCap len lenCap)) pre.gates,
    fit.2.2.trans <| Nat.add_le_add_left
      (Nat.mul_le_mul_right slot.queries (countCap len lenCap)) pre.queries⟩

variable (A : p.Matrix i) (key : p.Keys i) (H : D.oracle.Table i)
variable (privateLaw : PMF (PrivateTape p B i A))

local notation "word" => challengeCode p i (A,key)
local notation "physical" => Deferred.Label plan.prep word
local notation "state0" => Deferred.init plan.prep word H
local notation "stepAt" => Deferred.stage plan.prep word H plan.codes

/-- This record names the physical windows and their elementary semantic
requirements on one typed challenge. There is no premise on an acceptance
probability. The seed law belongs only to the preparatory circuit, while
the read slot and scheduler slots account for all interactive amplitudes. -/
structure LocalReplay where
  rawTape : physical → PrivateTape p B i A
  rawRead : ℕ → physical → Token D.oracle i (D.oracle.answerWidth i)
  rawActor : ℕ → physical → Bits W
  covered : plan.count ⟨i,(word).length⟩ = capRead + capActor
  hasOutput : 0 < (plan.prep.circuit.description i (word).length).outputWidth
  savesTape : ∀ j s u, Deferred.SeedSupport rawTape s u → Deferred.SeedSupport rawTape s (stepAt j u)
  savesRead : Deferred.Keeps rawRead stepAt
  savesActor : Deferred.Keeps rawActor (Deferred.Later stepAt capRead)
  savesEarlier : ∀ j (h : ReadHistory (O := D.oracle) (n := i) capRead) u,
    Deferred.Supported rawRead h u → Deferred.Supported rawRead h (stepAt (capRead+j) u)
  replay (s : PrivateTape p B i A) :
    TapeMatch I A key s.2 s.1 (fun _ => false) fits Z Adv room scratch decode H ψ idleRead idleActor
      capRead capActor rawRead rawActor stepAt
  sampling : ∀ s, Deferred.seedState rawTape state0 s =
    (Real.sqrt (privateLaw s).toReal : ℂ) • (replay s).initial
  readBound : ∀ s : PrivateTape p B i A,
    (prelude (R := R) I A key s.2 s.1 fits scratch decode).within capRead
  actorBound : ∀ (s : PrivateTape p B i A) cache,
    (runCached (R := R) I A key s.2 s.1 (fun _ => false) fits Z Adv room cache).within capActor
  outputBit : ∀ y : physical, (Deferred.run stepAt state0 (capRead+capActor)).ofLp y ≠ 0 →
    y ⟨0, hasOutput.trans_le (plan.prep.circuit.wellFormed i (word).length).output_le⟩ =
      let s := rawTape y
      terminalAccept (R := R) I A key s.2 s.1 (fun _ => false) fits Z Adv room scratch decode
        idleRead idleActor capRead capActor
        (Deferred.history rawRead capRead y) (Deferred.history rawActor capActor y)

theorem LocalReplay.per_table (L : LocalReplay p B D ports i Z Adv ψ fits room scratch decode
    idleRead idleActor capRead capActor plan A key H privateLaw) :
    let _ := HonestSimulation.Packed.finiteSender p B i A
    (((plan.test).output word H) true).toReal =
      ProofInterface.average privateLaw fun s =>
        glueScore I A key s.2 s.1 (fun _ => false) fits Z Adv room scratch decode H ψ := by
  let _ := HonestSimulation.Packed.finiteSender p B i A
  classical
  dsimp only
  let accept (h : Deferred.SeedHistory (S := PrivateTape p B i A)
      (X := Token D.oracle i (D.oracle.answerWidth i)) (K := Bits W) capRead capActor) : Bool :=
    terminalAccept (R := R) I A key h.1.2 h.1.1 (fun _ => false) fits Z Adv room scratch decode
      idleRead idleActor capRead capActor h.2.1 h.2.2
  rw [Deferred.native_seeded_readout plan.prep word H plan.count plan.codes plan.countTime plan.codesTime
    plan.valid L.hasOutput capRead capActor L.covered L.rawTape L.rawRead L.rawActor
    L.savesTape L.savesRead L.savesActor L.savesEarlier accept L.outputBit]
  unfold ProofInterface.average
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [← TapeMatch.score I A key s.2 s.1 (fun _ => false) fits Z Adv room scratch decode H ψ
    idleRead idleActor capRead capActor L.rawRead L.rawActor stepAt (L.replay s)
    (L.readBound s) (L.actorBound s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  unfold Deferred.seededBranch Deferred.inBranch accept
  rw [L.sampling s, Deferred.branch_smul, Deferred.branch_smul]
  have factor (v : Deferred.Space physical) :
      ‖(Real.sqrt (privateLaw s).toReal : ℂ) • v‖ ^ 2 =
        (privateLaw s).toReal * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [factor]
  split <;> simp_all


section Statistical

variable (coins : p.Matrix i → PMF (PC i)) (precision : ℕ) {εp : ℝ≥0}

@[expose] noncomputable def sampledTapeLaw (factor : p.Matrix i) : PMF (PrivateTape p B i factor) :=
  drawPrivate p B i factor (coins factor) (PackedSampling.fieldVector (p.q i) (p.rows i) precision).eval

local notation "law" => sampledTapeLaw p B i coins precision

/-- One actual uniform oracle circuit implements the sampled experiment on
all encoded challenges. The prover-coin sampler and finite-field sampler
are charged once for a single decision invocation. -/
theorem NativePlan.implementationError
    (tapes : ∀ factor, Cslib.Probability.CloseTo (B.proofSystem i factor).proverTape (coins factor) εp)
    (faithful : ∀ (x : D.oracle.Address i) (y : D.oracle.Value i x),
      decode x (CircuitSchedule.responseEquiv _ (D.oracle.encode i x y)) = y)
    (unit : ‖ψ‖ = 1)
    (localCorrect : ∀ factor k table,
      LocalReplay p B D ports i Z Adv ψ fits room scratch decode
        idleRead idleActor capRead capActor plan factor k table (law factor))
    (c : Challenge (p.q i) (p.rows i) (p.dim i)) :
    |HonestSimulation.Packed.reduction p B D ports i Z Adv ψ c -
      (plan.test).score (challengeCode p i) c| ≤
        (εp : ℝ) + ((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0) := by
  have scored := sampledReduction_nativeScore p B i D ports Z Adv ψ fits room scratch decode
    law (challengeCode p i) plan.test
    (fun A k H => LocalReplay.per_table p B D ports i Z Adv ψ fits room scratch decode
      idleRead idleActor capRead capActor plan A k H (law A) (localCorrect A k H))
  rw [scored]
  exact sampledReduction_field p B i D ports Z Adv ψ fits room scratch decode coins precision
    tapes faithful unit c

/-- Apply the ordinary LWE hypothesis to the assembled one-sample circuit.
The hypotheses describe the finite gate/query caps and individual wire maps. -/
theorem NativePlan.reductionWithin (budget : OracleCircuit.Resources) {εlwe : ℝ}
    (lwe : DecisionWithin D.oracle i (challengeCode p i) (fieldNoise p B i) (challengeLength p i) budget εlwe)
    (fitsBudget : ∀ len ≤ challengeLength p i, let F := (plan.test).circuit.description i len
      F.instructions.Within F.width budget)
    (tapes : ∀ factor, Cslib.Probability.CloseTo (B.proofSystem i factor).proverTape (coins factor) εp)
    (faithful : ∀ (x : D.oracle.Address i) (y : D.oracle.Value i x),
      decode x (CircuitSchedule.responseEquiv _ (D.oracle.encode i x y)) = y)
    (unit : ‖ψ‖ = 1)
    (localCorrect : ∀ factor k table,
      LocalReplay p B D ports i Z Adv ψ fits room scratch decode
        idleRead idleActor capRead capActor plan factor k table (law factor)) :
    SenderLWE.advantage (fieldNoise p B i) (HonestSimulation.Packed.reduction p B D ports i Z Adv ψ) ≤
      εlwe + 2 * ((εp : ℝ) + ((p.rows i : ℝ≥0) / 2 ^ precision : ℝ≥0)) := by
  apply HonestSimulation.Packed.reduction_within p B D ports i Z Adv ψ (challengeCode p i)
    (challengeLength p i) budget lwe plan.test ⟨challengeCode_within p i, fitsBudget⟩
  exact NativePlan.implementationError p B D ports i Z Adv ψ fits room scratch decode idleRead idleActor
    capRead capActor plan coins precision tapes faithful unit localCorrect

end Statistical

end EchoOT.HonestSimulation.Decision.Packed
