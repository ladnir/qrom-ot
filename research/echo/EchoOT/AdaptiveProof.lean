module

public import EchoOT.ProofInterface
public import CslibFrontier.Probability.PMF.Map

/-!
# An adaptive continuation for a local-QROM proof switch

The measured prefix fixes the classical history and retains its quantum branch.
A trusted request program may perform classical reads of the MR19 domain before the
proof call. A continuation can measure another coherent schedule, draw a fresh private
tape, or make a final measurement. It gets the public statement and proof and runs
all coherent calls against the current table.
-/

public section

namespace EchoOT.AdaptiveProof

open Cslib.Quantum Finset
open Cslib.Probability.PMF
open ProofInterface (average)
open scoped BigOperators ENNReal

section Averages

theorem average_sum {X Y : Type} [Fintype X] [Fintype Y]
    (draw : PMF X) (f : X → Y → ℝ) :
    average draw (fun i => ∑ j, f i j) = ∑ j, average draw (fun i => f i j) := by
  simp only [average, mul_sum]
  exact sum_comm

theorem average_comm {X Y : Type} [Fintype X] [Fintype Y]
    (x : PMF X) (y : PMF Y) (f : X → Y → ℝ) :
    average x (fun i => average y (f i)) = average y (fun j => average x (fun i => f i j)) := by
  simp only [average, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem average_uniform {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    average (uniformOfFintype X) f = 𝔼 x, f x := by
  simp only [average, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

theorem average_bind {X Y : Type} [Fintype X] [Fintype Y] (draw : PMF X)
    (next : X → PMF Y) (f : Y → ℝ) :
    average (draw.bind next) f = average draw (fun x => average (next x) f) := by
  simp only [average, Cslib.Probability.PMF.bind_apply_toReal, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_assoc _ _ _

theorem average_map {X Y : Type} [Fintype X] [Fintype Y] (draw : PMF X)
    (map : X → Y) (f : Y → ℝ) :
    average (draw.map map) f = average draw (fun x => f (map x)) := by
  classical
  simp only [average, Cslib.Probability.PMF.map_apply_toReal, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Averages

/-- Every stage sees the residual of the same live interaction. Only the terminal
case measures an acceptance bit. A sample is an independent classical PMF draw. -/
inductive Tail (A Z : Type) (width : ℕ) [Fintype A] [Fintype Z] : Type 1
  | terminal (event : Finset (MeasuredQueries.Basis A width Z))
  | observe {X : Type} [outcomes : Fintype X] (schedule : MeasuredQueries.Schedule A width Z X)
      (next : X → Tail A Z width)
  | sample {X : Type} [coins : Fintype X] (law : PMF X) (next : X → Tail A Z width)

namespace Tail

variable {A Z : Type} {width : ℕ} [Fintype A] [Fintype Z]

@[expose] noncomputable def score (H : A → BitVec width) :
    Tail A Z width → Hybrid.Registers A width Z → ℝ
  | .terminal event, ψ => measureProb ψ event
  | .observe (outcomes := _) schedule next, ψ =>
    ∑ x, score H (next x) (MeasuredQueries.branch H ψ schedule x)
  | .sample (coins := _) law next, ψ =>
    average law fun x => score H (next x) ψ

/-- A per-path query cap. Every branch of a private sample counts toward the
worst case. This is a query bound. Native running time has a separate lowering. -/
@[expose] def within : Tail A Z width → ℕ → Prop
  | .terminal _, _ => True
  | .observe (outcomes := _) schedule next, budget =>
    MeasuredQueries.queries schedule ≤ budget ∧
      ∀ x, within (next x) (budget - MeasuredQueries.queries schedule)
  | .sample (coins := _) _ next, budget => ∀ x, within (next x) budget

theorem score_bounds (H : A → BitVec width) (tail : Tail A Z width)
    (ψ : Hybrid.Registers A width Z) :
    0 ≤ tail.score H ψ ∧ tail.score H ψ ≤ ‖ψ‖ ^ 2 := by
  induction tail generalizing ψ with
  | terminal event =>
    exact ⟨measureProb_nonneg _ _, (measureProb_le_measureProb_univ _ _).trans_eq (measureProb_univ _)⟩
  | observe schedule next ih =>
    exact ⟨sum_nonneg (fun x _ => (ih x _).1),
      (sum_le_sum fun x _ => (ih x _).2).trans_eq (MeasuredQueries.branch_total _ H ψ)⟩
  | sample law next ih =>
    exact ⟨(ProofInterface.average_const law 0).symm.le.trans
        (ProofInterface.average_mono law fun x => (ih x ψ).1),
      (ProofInterface.average_mono law fun x => (ih x ψ).2).trans
        (ProofInterface.average_const law (‖ψ‖ ^ 2)).le⟩

end Tail

section Tests

variable {K Q V I W Proof Z M : Type} {width : ℕ}
variable [Fintype K] [Fintype Q] [Fintype Z] [Fintype M]

/-- The trusted request can read the current MR19 values only at named addresses.
It does not pass the table or the certified witness to the continuation. The caller can
fix a trusted private tape before choosing this test and use its own portion after the proof. -/
structure Test (K Q V I W Proof Z M : Type) (width : ℕ) (valid : I → W → Prop)
    [Fintype K] [Fintype Q] [Fintype Z] [Fintype M] where
  before : ProofInterface.Prefix K Q V Z M width
  prepare : M → ProofInterface.Action K K false (Option (ProofInterface.TrueRequest valid))
  after : M → Option (I × Proof) → Tail (K ⊕ Q) Z width

variable {valid : I → W → Prop}

/-- The query cap covers the prefix, trusted classical reads, and the entire suffix.
The prover's and simulator's own operations have their independent cost bounds. -/
@[expose] def Test.within (test : Test K Q V I W Proof Z M width valid) (budget : ℕ) : Prop :=
  ∃ reads tail, MeasuredQueries.queries test.before.schedule + reads + tail ≤ budget ∧
    (∀ m, (test.prepare m).within reads) ∧ ∀ m output, (test.after m output).within tail

/-- A flat continuation is a special case with no additional trusted reads or private draws. -/
@[expose] def fromFlat {N : Type} [Fintype N]
    (test : ProofInterface.ZeroKnowledgeTest K Q V I W Proof Z M N width valid) :
    Test K Q V I W Proof Z M width valid where
  before := test.pre
  prepare := fun m => .done (test.select m)
  after := fun m packet => .observe (test.tail.schedule m packet) fun x =>
    .terminal (test.tail.accepts m packet x)

variable [DecidableEq K] [DecidableEq Q]

@[expose] noncomputable def onHistory {write : Bool}
    (test : Test K Q V I W Proof Z M width valid)
    (algorithm : I → W → ProofInterface.Action Q V write Proof)
    (H : ProofInterface.Tables K Q V) (m : M) : ℝ :=
  let req := ((test.prepare m).run H.1).1
  let issued := ProofInterface.Experiment.issue algorithm H req
  (test.after m issued.1).score (issued.2.encode test.before.mr test.before.proof) (test.before.branch H m)

/-- Condition on the original tables. The request program performs its actual classical
reads, then the single proof call updates at most the proof domain. The residual state never
changes during either of these classical calls. -/
@[expose] noncomputable def atTable {Tape : Type} [Fintype Tape] {write : Bool}
    (test : Test K Q V I W Proof Z M width valid) (draw : PMF Tape)
    (algorithm : I → W → Tape → ProofInterface.Action Q V write Proof)
    (H : ProofInterface.Tables K Q V) : ℝ :=
  ∑ m, average draw fun tape => onHistory test (fun i w => algorithm i w tape) H m

variable [Fintype V]

@[expose] noncomputable def game {Tape : Type} [Fintype Tape] {write : Bool}
    (test : Test K Q V I W Proof Z M width valid) (draw : PMF Tape)
    (algorithm : I → W → Tape → ProofInterface.Action Q V write Proof) : ℝ :=
  𝔼 H : ProofInterface.Tables K Q V, atTable test draw algorithm H

theorem fromFlat_game {N Tape : Type} [Fintype N] [Fintype Tape] [Nonempty K] [Nonempty V] {write : Bool}
    (test : ProofInterface.ZeroKnowledgeTest K Q V I W Proof Z M N width valid)
    (draw : PMF Tape) (algorithm : I → W → Tape → ProofInterface.Action Q V write Proof) :
    game (fromFlat test) draw algorithm =
      ProofInterface.Experiment.proofGame draw algorithm test.pre test.select test.tail := by
  let replay (H : ProofInterface.Tables K Q V) (tape : Tape) (m : M) :=
    let issued := ProofInterface.Experiment.issue (fun i w => algorithm i w tape) H (test.select m)
    test.tail.accept (issued.2.encode test.pre.mr test.pre.proof) m issued.1 (test.pre.branch H m)
  have fixed (H : ProofInterface.Tables K Q V) :
      atTable (fromFlat test) draw algorithm H = average draw (fun tape => ∑ m, replay H tape m) := by
    rw [average_sum]
    rfl
  unfold game ProofInterface.Experiment.proofGame ProofInterface.Experiment.score
  simp_rw [fixed, ← average_uniform]
  exact average_comm (uniformOfFintype (ProofInterface.Tables K Q V)) draw _

end Tests

section Security

variable {K Q V I W P PC SC : Type} {width : ℕ}
variable [Fintype K] [Fintype Q]

/-- Admission is supplied by the computational model of the adaptive caller, including
the trusted request computation, read script, tape samplers, and all remaining stages. -/
structure Admissible (K Q V I W P : Type) (width : ℕ) (valid : I → W → Prop)
    [Fintype K] [Fintype Q] where
  allows : ∀ {Z M : Type} [Fintype Z] [Fintype M], Test K Q V I W P Z M width valid → Prop

@[expose] def Admissible.queryBound (valid : I → W → Prop) (budget : ℕ) :
    Admissible K Q V I W P width valid where
  allows := fun test => test.within budget

variable [DecidableEq K] [DecidableEq Q] [Fintype V] [Fintype PC] [Fintype SC]

/-- Generic online zero knowledge against staged adaptive observers. The prover and fixed
simulator are unchanged. The two games use the same live prefix and continuation. -/
@[expose] def ZeroKnowledge (valid : I → W → Prop) (S : ProofInterface.Scheme Q V I W P PC SC)
    (tests : Admissible K Q V I W P width valid) (ε : ℝ) : Prop :=
  ∀ {Z M : Type} [Fintype Z] [Fintype M] (test : Test K Q V I W P Z M width valid),
    tests.allows test →
      |game test S.proverTape S.prove - game test S.simTape (fun i _ => S.simulate i)| ≤ ε

end Security

end EchoOT.AdaptiveProof
