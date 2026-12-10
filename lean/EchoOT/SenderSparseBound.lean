module

public import EchoOT.SenderBound
public import EchoOT.SenderSparseSoundness
public import EchoOT.PackedSenderBound

/-!
# Sender security using a sparse soundness observer

The proof adversary receives an ordinary immutable joint oracle. Its two local overrides
implement the simulator's writes to the MR19 domain. Its program and advice do not
contain the original random table. Admission can therefore be checked on a single
observer per independent public matrix and pair of private seeds.
-/
public section
namespace EchoOT.SenderBound.Protocol

open SenderLWE SenderSoundness SenderSparseSoundness
open ReceiverPrefix (Setup Key)
open ProofInterface Finset
open scoped BigOperators Classical

variable {q N n w : ℕ} [Fact q.Prime] {Q V Z M T L SC : Type}
variable [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
    [Fintype Z] [Fintype M] [Fintype T] [Fintype L]
variable (P : SenderBound.Protocol q N n w Q V Z M T L SC)
  (schedules : Setup q N n → Real.Branches (Key q N) → Family q N Q Z M T w)

@[expose] def overrides (A : Setup q N n) (s : Seeds q N n) : Parameters (Key q N) :=
  ⟨normalKey A (s false).1,(s true).2,(s false).2,normalKey A (s true).1⟩

@[expose] noncomputable def sparseTest (A : Setup q N n) (s : Seeds q N n) :=
  SenderSparseSoundness.soundnessTest (overrides A s) (P.choice A) (P.experiment.pre A) (P.after A)
    (schedules A (labelledAddresses s))

/-- The only property of the generic proof used for a corrupt sender. -/
def Sound (A : Setup q N n) (tests : P.TestClass A) (ε : ℝ) : Prop :=
  ∀ {Z' M' : Type} [Fintype Z'] [Fintype M'],
    ∀ test : SoundnessTest (Key q N) Q V (Statement (P.primitives A)) (P.primitives A).Proof Z' M' w,
    tests.soundness test → Experiment.soundnessError (valid := relation (P.primitives A))
      (P.scheme A) test.pre test.submit ≤ ε

omit [Nonempty V] in
theorem sparse_queries (A : Setup q N n) (s : Seeds q N n) :
    MeasuredQueries.queries (P.sparseTest schedules A s).pre.schedule =
      MeasuredQueries.queries (P.before A) + (schedules A (labelledAddresses s)).queries :=
  SenderSparseSoundness.soundnessTest_queries (overrides A s) (P.choice A) (P.experiment.pre A) (P.after A) (schedules A (labelledAddresses s))

private theorem outer (noise : PMF (ZMod q)) (mode : OutcomeMode) :
    P.output noise mode = 𝔼 A : Setup q N n,
      average (seedLaw noise) fun zero => average (seedLaw noise) fun one =>
        𝔼 H : Tables (Key q N) Q V, ∑ m, P.labelled mode A H (label false zero one) m := by
  apply expect_congr rfl
  intro A _
  simp only [← AdaptiveProof.average_uniform]
  rw [AdaptiveProof.average_comm]
  apply congrArg (average (seedLaw noise))
  funext zero
  exact AdaptiveProof.average_comm _ _ _

variable (shape : ∀ A t m, (schedules A t).forHistory m = (P.after A).confirm m t)

/-- The false-acceptance probability of the actual sparse observer. -/
@[expose] noncomputable def sparseError (A : Setup q N n) (s : Seeds q N n) : ℝ :=
  let t := P.sparseTest schedules A s
  Experiment.soundnessError (valid := relation (P.primitives A)) (P.scheme A) t.pre t.submit

/-- Draw the public matrix and the two independent labelled seed tapes.
The observer in each draw keeps both oracle domains live. -/
@[expose] noncomputable def sparseErrorAverage (noise : PMF (ZMod q)) : ℝ :=
  𝔼 A : Setup q N n, average (seedLaw noise) fun zero => average (seedLaw noise) fun one =>
    P.sparseError schedules A (label false zero one)

private theorem average_gap_by_mass {X : Type} [Fintype X]
    (d : PMF X) (f g e : X → ℝ) (bound : ∀ x ∈ d.support, |f x - g x| ≤ e x) :
    |average d f - average d g| ≤ average d e := by
  unfold average
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ d.support
  · simp only [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (bound x hx) ENNReal.toReal_nonneg
  · simp [(d.apply_eq_zero_iff x).mpr hx]

include shape in
/-- The measured selected and extracted outcomes differ by at most the
false-acceptance mass of the specified sparse soundness game. -/
theorem sparse_soundness_direct (noise : PMF (ZMod q)) (ok : P.NormalOnSupport noise)
    (correct : ∀ A, ChallengeCorrect (P.primitives A)) :
    |P.output noise .selected - P.output noise .extracted| ≤ P.sparseErrorAverage schedules noise := by
  simp only [outer, ← expect_sub_distrib, sparseErrorAverage]
  apply (abs_expect_le _ _).trans (expect_le_expect fun A _ => ?_)
  apply average_gap_by_mass
  intro z hz
  apply average_gap_by_mass
  intro o ho
  let s := label false z o
  have supported : ∀ j, s j ∈ (seedLaw noise).support := by
    intro j
    cases j <;> assumption
  change |(𝔼 H : Tables (Key q N) Q V, ∑ m, P.labelled .selected A H s m) -
    (𝔼 H : Tables (Key q N) Q V, ∑ m, P.labelled .extracted A H s m)| ≤ P.sparseError schedules A s
  unfold sparseError sparseTest
  rw [SenderSparseSoundness.soundnessError_eq (overrides A s) (P.choice A)
    (P.experiment.pre A) (P.after A) (P.secrets A s) (schedules A (labelledAddresses s)) (P.scheme A)]
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le_expect fun H _ => ?_)
  exact P.table_gap schedules shape noise ok correct A H.1 s supported H.2

include shape in
theorem sparse_soundness (noise : PMF (ZMod q)) (ok : P.NormalOnSupport noise)
    (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (tests : ∀ A, P.TestClass A) {εsnd : ℝ} (sound : ∀ A, P.Sound A (tests A) εsnd)
    (admitted : ∀ A (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness (P.sparseTest schedules A s)) :
    |P.output noise .selected - P.output noise .extracted| ≤ εsnd := by
  simp only [outer, ← expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty fun A _ => ?_)
  apply average_gap_support
  intro z hz
  apply average_gap_support
  intro o ho
  let s := label false z o
  have supported : ∀ j, s j ∈ (seedLaw noise).support := by
    intro j
    cases j <;> assumption
  have forged := sound A (P.sparseTest schedules A s) (admitted A s supported)
  have eq := SenderSparseSoundness.soundnessError_eq (overrides A s) (P.choice A)
    (P.experiment.pre A) (P.after A) (P.secrets A s) (schedules A (labelledAddresses s)) (P.scheme A)
  change Experiment.soundnessError (valid := relation (P.primitives A)) (P.scheme A) _ _ ≤ εsnd at forged
  rw [show Experiment.soundnessError (valid := relation (P.primitives A)) (P.scheme A)
    (P.sparseTest schedules A s).pre (P.sparseTest schedules A s).submit = _ from eq] at forged
  apply le_trans _ forged
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le_expect fun H _ => ?_)
  exact P.table_gap schedules shape noise ok correct A H.1 s supported H.2

include shape in
/-- The complete staged sender bound using one decision sample and one proof adversary
with two sparse overrides. No zero-knowledge or completeness premise is used here. -/
theorem honest_to_extracted_sparse (noise : PMF (ZMod q)) (queries : ℕ)
    (budget : ∀ A, MeasuredQueries.queries (P.before A) ≤ queries)
    (ok : P.NormalOnSupport noise) (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (tests : ∀ A, P.TestClass A) {εsnd : ℝ} (sound : ∀ A, P.Sound A (tests A) εsnd)
    (admitted : ∀ A (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness (P.sparseTest schedules A s)) :
    |P.experiment.rawAccept noise - P.output noise .extracted| ≤ SenderLWE.Replay.firstFlightLoss q N queries +
      advantage noise (P.experiment.reduction noise) + εsnd := by
  have pre := P.experiment.raw_to_labelled noise queries budget
  rw [P.labelledNormal_eq] at pre
  exact (abs_sub_le _ (P.output noise .selected) _).trans (add_le_add pre
    (P.sparse_soundness schedules shape noise ok correct tests sound admitted))

end EchoOT.SenderBound.Protocol

namespace EchoOT.PackedSenderBound.Experiment

open SenderLWE SenderBound.Protocol
open ReceiverPrefix (Setup Key)
open ProofInterface

variable {q N n m ℓ g B w : ℕ} [Fact q.Prime] {hg : 0 < g} {Q V Z M T L Proof PC SC : Type}
variable [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V] [Fintype Z] [Fintype M]
    [Fintype T] [Fintype L]
variable (E : PackedSenderBound.Experiment q N n m ℓ w Q V Z M T L Proof PC SC g hg B)

/-- Packed Regev with generic adaptive soundness, tested by the explicit sparse observer.
All comparisons on this path charge a single decision challenge. -/
theorem sparse_bound (noise : PMF (ZMod q)) (queries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries)
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ))
    (spacing : 2 * N * B < q / 2 ^ g)
    (tests : ∀ A, E.protocol.TestClass A) {εsnd : ℝ} (sound : ∀ A, E.protocol.Sound A (tests A) εsnd)
    (admitted : ∀ A (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness (E.protocol.sparseTest E.receipt A s)) :
    |E.protocol.experiment.rawAccept noise - E.protocol.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss q N queries + advantage noise (E.protocol.experiment.reduction noise) + εsnd :=
  E.protocol.honest_to_extracted_sparse E.receipt E.receipt_eq noise queries cap
    (E.normal_on_support noise supported) (E.challenge_correct spacing) tests sound admitted

/-- In the query-bounded proof model the two schedule budgets imply sparse-test admission.
The LWE term remains the computational advantage of the explicitly constructed reduction. -/
theorem sparse_bound_query (noise : PMF (ZMod q)) (queries receiptQueries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries)
    (receiptCap : ∀ A t, (E.receipt A t).queries ≤ receiptQueries)
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ))
    (spacing : 2 * N * B < q / 2 ^ g) {εsnd : ℝ}
    (sound : ∀ A, E.protocol.Sound A (Admissible.queryBudgets
      (relation (E.protocol.primitives A)) 0 (queries + receiptQueries) 0) εsnd) :
    |E.protocol.experiment.rawAccept noise - E.protocol.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss q N queries + advantage noise (E.protocol.experiment.reduction noise) + εsnd := by
  apply E.sparse_bound noise queries cap supported spacing _ sound
  intro A s _
  change MeasuredQueries.queries (E.protocol.sparseTest E.receipt A s).pre.schedule ≤ _
  rw [E.protocol.sparse_queries]
  exact Nat.add_le_add (cap A) (receiptCap A _)

/-- A compiled decision circuit with implementation error η turns the measured
reduction advantage into the independently specified LWE bound plus 2η. -/
theorem sparse_bound_within (noise : PMF (ZMod q)) (queries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (E.before A) ≤ queries)
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ))
    (spacing : 2 * N * B < q / 2 ^ g)
    (tests : ∀ A, E.protocol.TestClass A) {εsnd : ℝ} (sound : ∀ A, E.protocol.Sound A (tests A) εsnd)
    (admitted : ∀ A (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness (E.protocol.sparseTest E.receipt A s))
    {O : LocalUC.Oracle} {security : ℕ} (encode : Challenge q N n ↪ List Bool)
    (inputLength : ℕ) (budget : Cslib.Quantum.OracleCircuit.Resources) {εlwe η : ℝ}
    (lwe : DecisionWithin O security encode noise inputLength budget εlwe)
    (test : NativeTest O security) (cost : test.within encode inputLength budget)
    (implementation : ∀ c, |E.protocol.experiment.reduction noise c - test.score encode c| ≤ η) :
    |E.protocol.experiment.rawAccept noise - E.protocol.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss q N queries + (εlwe + 2 * η) + εsnd := by
  have computational := E.protocol.experiment.endpoint_gap_within noise encode inputLength budget lwe test cost implementation
  rw [E.protocol.experiment.endpoint_gap] at computational
  exact (E.sparse_bound noise queries cap supported spacing tests sound admitted).trans
    (add_le_add (add_le_add (le_refl _) computational) (le_refl _))

end EchoOT.PackedSenderBound.Experiment
