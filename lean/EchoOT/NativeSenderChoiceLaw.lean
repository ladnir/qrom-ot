module

public import EchoOT.NativeSenderChoicePacked
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.LocalUC
import all EchoOT.PackedInstance
import all EchoOT.SenderLWE

/-!
# The packed corrupt-sender first-flight transition

The sampling law below identifies native acceptance with the raw endpoint
of the two-write and LWE replay. The replay uses the live controller
registers at the first honest choice and resumes with the supplied table.
-/

public section

namespace EchoOT.NativeSenderChoicePacked

open Cslib.Probability.PMF Finset LocalUC NativeReplay NativeReplayActors
open NativeReplayScheduler NativeSenderChoiceReadout PackedInstance ProofInterface
open scoped BigOperators ENNReal

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ)

private theorem average_map_enn {X Y : Type} (d : PMF X) (f : X → Y) (g : Y → ℝ≥0∞) :
    LocalUC.Instance.average (d.map f) g = LocalUC.Instance.average d (g ∘ f) := by
  classical
  unfold LocalUC.Instance.average
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  apply tsum_congr
  intro x
  simp_rw [ite_mul, zero_mul, tsum_ite_eq, Function.comp_apply]

private theorem ofReal_average {X : Type} [Fintype X] (d : PMF X) (f : X → ℝ)
    (positive : ∀ x, 0 ≤ f x) :
    LocalUC.Instance.average d (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (average d f) := by
  unfold LocalUC.Instance.average
  rw [tsum_fintype]
  have finite (x : X) : d x * ENNReal.ofReal (f x) ≠ ⊤ :=
    ENNReal.mul_ne_top (d.apply_ne_top x) ENNReal.ofReal_ne_top
  have finSum := ENNReal.sum_ne_top.mpr (fun x (_ : x ∈ univ) => finite x)
  rw [← ENNReal.ofReal_toReal finSum, ENNReal.toReal_sum (fun x _ => finite x)]
  apply congrArg ENNReal.ofReal
  apply sum_congr rfl
  intro x _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (positive x)]

omit [∀ j, Fintype (Q j)] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual tapes have exactly the field-noise law of the LWE experiment
after projecting to the secret, error residues and opposite address. -/
theorem native_seed_law (A : p.Matrix i) (H : D.oracle.Table i) :
    (((Instance p B D ports).realTapes i A H).eval.map
        (fun t => (tape p B D ports i A H t.1, t.1.opposite))) =
      SenderLWE.seedLaw (fieldNoise p B i) := by
  rw [realTapes_law p B D ports, PMF.map_bind, ← receiverSeed_law p B i A]
  have project (ρ : Real.ReceiverTape (primitives p B i A)) :
      (PMF.map (fun t => (tape p B D ports i A H t.1, t.1.opposite))
        ((senderTape p B i A).eval.map fun σ =>
          (((Instance p B D ports).routines i A).receiverTape H ρ,
            ((Instance p B D ports).routines i A).senderTape H σ))) =
        PMF.pure (receiverSeed p B i A ρ) := by
    rw [PMF.map_comp]
    exact PMF.map_const (senderTape p B i A).eval (receiverSeed p B i A ρ)
  simp_rw [project]
  rfl

local instance tableValues (x : D.oracle.Address i) : Fintype (D.oracle.Value i x) :=
  D.oracle.finite i x

variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)
variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

set_option backward.isDefEq.respectTransparency false in
/-- Native real acceptance and the input to the first-flight bound coincide
after sampling setup, the shared table, and the receiver's private seed. -/
theorem native_realAccept
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap) :
    (Instance p B D ports).realAccept i {0} Z Adv v =
      (replay p B D ports i fits Z Adv room cap physical logical v unit).rawAccept (fieldNoise p B i) := by
  let E := replay p B D ports i fits Z Adv room cap physical logical v unit
  let I := Instance p B D ports
  let noise := fieldNoise p B i
  let score (A : p.Matrix i) (H : Tables (p.Keys i) (Q i) (V i))
      (seed : SenderLWE.Seed (p.q i) (p.rows i) (p.dim i)) :=
    SenderProgramming.realAt (E.pre A) (E.choose A) (E.after A seed.1)
      (SenderLWE.normalKey A seed.1) H seed.2
  have positive (A : p.Matrix i) (H : Tables (p.Keys i) (Q i) (V i))
      (seed : SenderLWE.Seed (p.q i) (p.rows i) (p.dim i)) : 0 ≤ score A H seed := by
    unfold score SenderProgramming.realAt
    exact sum_nonneg (fun _ _ => (SenderProgramming.Continuation.accept_bounds _ _ _ _ _).1)
  have weighted (A : p.Matrix i) (H : D.oracle.Table i) :
      0 ≤ average (SenderLWE.seedLaw noise) (score A (D.tables i H)) :=
    (average_const _ 0).symm.le.trans (average_mono _ (positive A (D.tables i H)))
  have native (A : p.Matrix i) (H : D.oracle.Table i) :
      LocalUC.Instance.average (I.realTapes i A H).eval
        (fun ts => ENNReal.ofReal (accept Z Adv (I.real i {0} A H) (I.publicWord i {0} A)
          { endpoint := Network.initial ts, table := H, envLeft := Z.activations.eval i,
            sideLeft := Adv.activations.eval i } v)) =
      ENNReal.ofReal (average (SenderLWE.seedLaw noise) (score A (D.tables i H))) := by
    let forget (ts : Real.ReceiverTape (Bound p B D ports i A H) × Real.SenderTape (Bound p B D ports i A H)) :=
      (tape p B D ports i A H ts.1, ts.1.opposite)
    have pointwise (ts : Real.ReceiverTape (Bound p B D ports i A H) × Real.SenderTape (Bound p B D ports i A H)) :
        accept Z Adv (I.real i {0} A H) (I.publicWord i {0} A)
            { endpoint := Network.initial ts, table := H, envLeft := Z.activations.eval i,
              sideLeft := Adv.activations.eval i } v = score A (D.tables i H) (forget ts) := by
      exact native_realAt p B D ports i A H ts.1 ts.2 fits Z Adv room cap physical logical
        v unit zCap aCap
    simp_rw [pointwise]
    change LocalUC.Instance.average (I.realTapes i A H).eval
      ((fun s => ENNReal.ofReal (score A (D.tables i H) s)) ∘ forget) = _
    rw [← average_map_enn, native_seed_law p B D ports i A H]
    exact ofReal_average _ _ (positive A (D.tables i H))
  have outside (A : p.Matrix i) :
      0 ≤ average (D.oracle.sample i) (fun H =>
        average (SenderLWE.seedLaw noise) (score A (D.tables i H))) :=
    (average_const _ 0).symm.le.trans (average_mono _ (weighted A))
  let mean (A : p.Matrix i) := average (D.oracle.sample i) (fun H =>
    average (SenderLWE.seedLaw noise) (score A (D.tables i H)))
  let start (A : p.Matrix i) (H : D.oracle.Table i) :=
    LocalUC.Instance.average (I.realTapes i A H).eval (fun ts =>
      ENNReal.ofReal (accept Z Adv (I.real i {0} A H) (I.publicWord i {0} A)
        { endpoint := Network.initial ts, table := H, envLeft := Z.activations.eval i,
          sideLeft := Adv.activations.eval i } v))
  have liftMean : (fun A => LocalUC.Instance.average (D.oracle.sample i) (start A)) =
      fun A => ENNReal.ofReal (mean A) := by
    funext A
    refine (congrArg (LocalUC.Instance.average (D.oracle.sample i)) (funext (native A))).trans ?_
    exact ofReal_average _ _ (weighted A)
  unfold LocalUC.Instance.realAccept
  rw [setup_law]
  change (LocalUC.Instance.average (uniformOfFintype (p.Matrix i))
    (fun A => LocalUC.Instance.average (D.oracle.sample i) (start A))).toReal = _
  rw [liftMean]
  rw [ofReal_average _ _ outside, ENNReal.toReal_ofReal ((average_const _ 0).symm.le.trans (average_mono _ outside))]
  rw [AdaptiveProof.average_uniform]
  change (𝔼 A : p.Matrix i, average (D.oracle.sample i) (fun G =>
    average (SenderLWE.seedLaw noise) (score A (D.tables i G)))) = E.rawAccept noise
  unfold SenderLWE.Replay.rawAccept SenderProgramming.realAccept
  apply Finset.expect_congr rfl
  intro A _
  let read (T : Tables (p.Keys i) (Q i) (V i)) := average (SenderLWE.seedLaw noise) (score A T)
  change (average (D.oracle.sample i) fun G => read (D.tables i G)) = _
  rw [← AdaptiveProof.average_map (D.oracle.sample i) (D.tables i) read,
    D.sample_tables i, uniformOfFintype_prod]
  unfold read
  rw [AdaptiveProof.average_comm, SenderLWE.seedLaw, AdaptiveProof.average_bind]
  simp_rw [AdaptiveProof.average_map, AdaptiveProof.average_uniform]
  apply congrArg (ProofInterface.average (SenderLWE.tapeLaw noise))
  funext coins
  rw [expect_comm]
  apply expect_congr (Finset.ext fun _ => by simp)
  intro _ _
  rfl

/-- The real-to-labelled first-flight loss for the actual native controllers.
The remaining term is the advantage of the explicit single-sample replay. -/
theorem native_raw_to_labelled
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap) :
    let E := replay p B D ports i fits Z Adv room cap physical logical v unit
    let noise := fieldNoise p B i
    |(Instance p B D ports).realAccept i {0} Z Adv v - E.labelledNormal noise| ≤
      SenderLWE.Replay.firstFlightLoss (p.q i) (p.rows i) (suffixBudget D i Z Adv cap) +
        SenderLWE.advantage noise (E.reduction noise) := by
  dsimp only
  rw [native_realAccept p B D ports i fits Z Adv room cap physical logical v unit zCap aCap]
  exact SenderLWE.Replay.raw_to_labelled _ _ _
    (replay_queryCap p B D ports i fits Z Adv room cap physical logical v unit)

end EchoOT.NativeSenderChoicePacked
