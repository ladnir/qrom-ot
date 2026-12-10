module

public import EchoOT.SenderFirstBound
public import EchoOT.SenderSoundnessReadout
public import EchoOT.SenderMachineNative
public import EchoOT.SenderSoundPrefix

/-!
# The corrupt-sender comparison on one measured execution

The LWE reduction runs the selected receiver with its locally generated secret. After
both keys have the normal law the two labelled secrets are available to the simulator.
A single post-disclosure continuation represents the environment in both games.
-/
public section
namespace EchoOT.SenderBound

open Finset ProofInterface SenderLWE SenderProgramming SenderSoundness
open ReceiverPrefix (Setup Key)
open Cslib.Probability.PMF
open scoped BigOperators Classical

variable {q N n w : ℕ} [Fact q.Prime] {Q V Z M T L SC : Type}
variable [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V] [Fintype Z] [Fintype M]
    [Fintype T] [Fintype L]

structure Protocol (q N n w : ℕ) (Q V Z M T L SC : Type) [Fact q.Prime]
    [Fintype Q] [Fintype Z] [Fintype M] [Fintype T] [Fintype L] where
  primitives : Setup q N n → Real.Primitives (Key q N)
  secret : (A : Setup q N n) → Secret q n → (primitives A).Secret
  scheme : (A : Setup q N n) → Scheme Q V (Statement (primitives A)) (Witness (primitives A))
    (primitives A).Proof (primitives A).ProofCoins SC
  mrCode : Key q N ↪ BitVec w
  proofCode : V ↪ BitVec w
  state : ProofInterface.Workspace (Key q N) Q Z w
  normalized : ‖state‖ = 1
  before : Setup q N n → MeasuredQueries.Schedule (Key q N ⊕ Q) w Z M
  choice : Setup q N n → M → Option Bool
  after : (A : Setup q N n) → FlightReplay (primitives A) Q Z M T L w

namespace Protocol

variable (P : Protocol q N n w Q V Z M T L SC)

abbrev Index (q N n : ℕ) := Setup q N n × Tape q N n

@[expose] def selectedFamily : Readout.Family (Key q N) Q V Z M (Index q N n) w :=
  fun (A,s) => (P.after A).tail (P.scheme A) (fun _ _ => P.secret A s.1) .selected

abbrev Outcome := Readout.Outcome P.mrCode P.proofCode P.selectedFamily

@[expose] noncomputable def experiment :
    SenderLWE.Replay q N n Q V Z M (Outcome P) w where
  mr := P.mrCode
  proof := P.proofCode
  initial := P.state
  normalized := P.normalized
  before := P.before
  choose := P.choice
  after := fun A s => Readout.programmedContinuation P.mrCode P.proofCode P.selectedFamily (A,s)

abbrev Seeds (q N n : ℕ) := Real.Branches (Seed q N n)

@[expose] def networkFlight (choice : Option Bool) (seeds : Seeds q N n) : Flight (Key q N) :=
  match choice with
  | none => .waiting
  | some b => if (seeds false).2 = (seeds true).2 then .abort b else .sent b (labelledAddresses seeds)

@[expose] def current (A : Setup q N n) (H : Tables (Key q N) Q V) (choice : Option Bool)
    (seeds : Seeds q N n) := if choice.isSome then labelledUpdate A H seeds else H

/-- Each labelled secret is private receiver or simulator state. The environment sees
the first packet, echo and receiver output through the flight replay. -/
@[expose] noncomputable def labelled (mode : OutcomeMode) (A : Setup q N n)
    (H : Tables (Key q N) Q V) (seeds : Seeds q N n) (m : M) : ℝ :=
  let G := current A H (P.choice A m) seeds
  let sk := fun (_ j : Bool) => P.secret A (seeds j).1.1
  ((P.after A).tail (P.scheme A) sk mode G m (networkFlight (P.choice A m) seeds)).score
    (G.encode P.mrCode P.proofCode) ((P.experiment.pre A).branch H m)


omit [Nonempty V] in
theorem labelled_eq (A : Setup q N n) (H : Tables (Key q N) Q V) (s : Seeds q N n) (m : M) :
    P.experiment.labelledBranch A H m s = P.labelled .selected A H s m := by
  cases e : P.choice A m with
  | none =>
    simp only [labelled, SenderLWE.Replay.labelledBranch, SenderLWE.Replay.roleBranch, experiment,
      e, Option.getD_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      networkFlight, flight, current, Readout.programmedContinuation_accept, selectedFamily,
      FlightReplay.tail]
  | some b =>
    rw [P.experiment.labelledBranch_issued A H m s (b := b) (by exact e)]
    simp only [labelled, e, networkFlight, current, Option.isSome_some, ↓reduceIte, experiment,
      Readout.programmedContinuation_accept, selectedFamily]
    apply congrArg (fun t : AdaptiveProof.Tail _ _ _ => t.score _ _)
    apply FlightReplay.selected_secret_eq_at
    intro j t h
    split at h
    · contradiction
    · cases h
      rfl

/-- Average the original table, the receiver's two independently labelled private tapes
and the full measured history. -/
@[expose] noncomputable def output (noise : PMF (ZMod q)) (mode : OutcomeMode) : ℝ :=
  𝔼 A : Setup q N n, 𝔼 H : Tables (Key q N) Q V,
    average (seedLaw noise) fun zero => average (seedLaw noise) fun one =>
      ∑ m, P.labelled mode A H (label false zero one) m

theorem labelledNormal_eq (noise : PMF (ZMod q)) :
    P.experiment.labelledNormal noise = P.output noise .selected := by
  simp only [SenderLWE.Replay.labelledNormal, output, P.labelled_eq]

theorem average_gap_support {X : Type} [Fintype X] (law : PMF X)
    (f g : X → ℝ) {ε : ℝ} (h : ∀ x ∈ law.support, |f x - g x| ≤ ε) :
    |average law f - average law g| ≤ ε := by
  classical
  have trim (b : X → ℝ) :
      average law b = average law (fun x => if x ∈ law.support then b x else 0) := by
    unfold average
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ law.support
    · simp [hx]
    · simp [hx, (law.apply_eq_zero_iff x).mpr hx]
  rw [trim f, trim g]
  apply average_gap_le
  intro x
  by_cases hx : x ∈ law.support
  · simpa only [hx, ↓reduceIte] using h x hx
  · obtain ⟨y,hy⟩ := law.support_nonempty
    simpa only [hx, ↓reduceIte, sub_self, abs_zero] using (abs_nonneg _).trans (h y hy)

private theorem reorder {X Y K Q V : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Q]
    [Fintype V] [DecidableEq K] [DecidableEq Q] [Nonempty K] [Nonempty V] (μ : PMF X) (ν : PMF Y)
    (f : Tables K Q V → X → Y → ℝ) :
    (𝔼 H : Tables K Q V, average μ fun x => average ν fun y => f H x y) =
      𝔼 mr : K → K, average μ fun x => average ν fun y => 𝔼 G : Q → V, f (mr,G) x y := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply expect_congr rfl
  intro mr _
  simp only [← AdaptiveProof.average_uniform]
  rw [AdaptiveProof.average_comm]
  apply congrArg (average μ)
  funext x
  exact AdaptiveProof.average_comm _ _ _

theorem output_fixed_mr (noise : PMF (ZMod q)) (mode : OutcomeMode) :
    P.output noise mode = 𝔼 A : Setup q N n, 𝔼 mr : Key q N → Key q N,
      average (seedLaw noise) fun zero => average (seedLaw noise) fun one =>
        𝔼 G : Q → V, ∑ m, P.labelled mode A (mr,G) (label false zero one) m := by
  apply expect_congr rfl
  intro A _
  exact reorder _ _ _



open SenderSoundPrefix

@[expose] def fixed (A : Setup q N n) (H : Key q N → Key q N) (s : Seeds q N n) :
    FixedFlight (Key q N) :=
  ⟨H,normalKey A (s false).1,(s true).2,(s false).2,normalKey A (s true).1⟩

omit [Fact q.Prime] in
private theorem address_order (s : Seeds q N n) :
    orient false (s true).2 (s false).2 = labelledAddresses s := by
  funext b
  cases b <;> rfl

private theorem launch_eq (A : Setup q N n) (H : Key q N → Key q N) (c : Option Bool)
    (s : Seeds q N n) : (fixed A H s).launch c = networkFlight c s := by
  cases c <;> simp [fixed, FixedFlight.launch, networkFlight, address_order]

omit [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V] in
private theorem tables_eq (A : Setup q N n) (H : Key q N → Key q N) (c : Option Bool)
    (G : Q → V) (s : Seeds q N n) : ((fixed A H s).current c, G) = current A (H,G) c s := by
  exact FixedFlight.current_eq (fixed A H s) c G

@[expose] def secrets (A : Setup q N n) (s : Seeds q N n) (_ j : Bool) := P.secret A (s j).1.1

abbrev Family (q N : ℕ) [Fact q.Prime] (Q Z M T : Type) (w : ℕ)
    [Fintype Q] [Fintype Z] [Fintype T] := ScheduleFamily (Key q N) Q Z M w T

variable (schedules : Setup q N n → Real.Branches (Key q N) → Family q N Q Z M T w)

@[expose] noncomputable def trialAt (A : Setup q N n) (mr : Key q N → Key q N) (s : Seeds q N n) :=
  SenderSoundPrefix.trial (fixed A mr s) (P.choice A) (P.after A) (P.secrets A s)
    (P.experiment.pre A) (schedules A (labelledAddresses s))

variable (shape : ∀ A t m, (schedules A t).forHistory m = (P.after A).confirm m t)

@[expose] def NormalOnSupport (noise : PMF (ZMod q)) : Prop :=
  ∀ A (x : Seed q N n), x ∈ (seedLaw noise).support →
    ∃ e, normalKey A x.1 = (P.primitives A).normalKey (P.secret A x.1.1) e

omit [DecidableEq Q] [Fintype V] [Nonempty V] in
private theorem normal_at (noise : PMF (ZMod q)) (ok : P.NormalOnSupport noise)
    (A : Setup q N n) (mr : Key q N → Key q N) (s : Seeds q N n)
    (sampled : ∀ j, s j ∈ (seedLaw noise).support) (c : Option Bool) :
    FlightReplay.Normal (P := P.primitives A) (P.secrets A s) ((fixed A mr s).current c)
      ((fixed A mr s).launch c) := by
  cases c with
  | none => trivial
  | some b =>
    by_cases eq : (s false).2 = (s true).2
    · simp [fixed, FixedFlight.launch, eq, FlightReplay.Normal]
    · simp only [fixed, FixedFlight.launch, eq, ↓reduceIte, FlightReplay.Normal]
      intro _ j
      obtain ⟨e,he⟩ := ok A (s j) (sampled j)
      refine ⟨e, ?_⟩
      change _ = (P.primitives A).normalKey (P.secret A (s j).1.1) e
      rw [← he]
      cases j <;> simp [orient, FixedFlight.current, eq]

variable [∀ A, Fintype (P.primitives A).ProofCoins] [Fintype SC]

abbrev TestClass (A : Setup q N n) := ProofInterface.Admissible (Key q N) Q V
  (Statement (P.primitives A)) (Witness (P.primitives A)) (P.primitives A).Proof w (relation (P.primitives A))

include shape

omit [Nonempty V] [∀ A, Fintype (P.primitives A).ProofCoins] [Fintype SC] in
/-- All proof-table-dependent first-flight histories enter one soundness observer. Only
the original MR table and independently drawn private tapes are fixed before its game. -/
theorem table_gap (noise : PMF (ZMod q)) (ok : P.NormalOnSupport noise)
    (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (A : Setup q N n) (mr : Key q N → Key q N) (s : Seeds q N n)
    (sampled : ∀ j, s j ∈ (seedLaw noise).support)
    (G : Q → V) :
    |(∑ m, P.labelled .selected A (mr,G) s m) -
      ∑ m, P.labelled .extracted A (mr,G) s m| ≤
        (P.trialAt schedules A mr s).badAtTable (P.scheme A) G := by
  let X := P.trialAt schedules A mr s
  have eqbad := SenderSoundPrefix.trial_badAtTable (fixed A mr s) (P.choice A) (P.after A)
    (P.secrets A s) (P.experiment.pre A) (schedules A (labelledAddresses s)) (P.scheme A) G
    (by intro m b hb hd; simpa only [fixed, address_order] using shape A (labelledAddresses s) m)
  rw [show X.badAtTable (P.scheme A) G = _ from eqbad]
  have h := (P.after A).sum_gap (P.scheme A) (correct A) (P.secrets A s) P.mrCode P.proofCode
    (fun m => ((fixed A mr s).current (P.choice A m),G))
    (fun m => (fixed A mr s).launch (P.choice A m)) ((P.experiment.pre A).branch (mr,G))
    (fun m => P.normal_at noise ok A mr s sampled (P.choice A m))
  have sk : P.secrets A s = (fun _ j : Bool => P.secret A (s j).1.1) := rfl
  have orig : (fixed A mr s).original = mr := rfl
  simpa only [tables_eq, launch_eq, labelled, sk, orig, experiment, SenderLWE.Replay.pre] using h

omit [Nonempty V] in
/-- All proof-table-dependent first-flight histories enter one soundness observer. Only
the original MR table and independently drawn private tapes are fixed before its game. -/
theorem fixed_gap (noise : PMF (ZMod q)) (ok : P.NormalOnSupport noise)
    (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (A : Setup q N n) (mr : Key q N → Key q N) (s : Seeds q N n)
    (sampled : ∀ j, s j ∈ (seedLaw noise).support)
    (tests : P.TestClass A) {εcmp εsnd εzk : ℝ}
    (secure : Satisfies (relation (P.primitives A)) (P.scheme A) tests εcmp εsnd εzk)
    (admitted : tests.soundness ((P.trialAt schedules A mr s).soundnessTest 0)) :
    |(𝔼 G : Q → V, ∑ m, P.labelled .selected A (mr,G) s m) -
      𝔼 G : Q → V, ∑ m, P.labelled .extracted A (mr,G) s m| ≤ εsnd := by
  let X := P.trialAt schedules A mr s
  have bad := secure.soundness (X.soundnessTest 0) admitted
  rw [SenderSoundness.Trial.soundnessError_eq] at bad
  apply le_trans _ bad
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply expect_le_expect
  intro G _
  exact P.table_gap schedules shape noise ok correct A mr s sampled G

/-- Soundness for the genuine verifier on the actual two-normal first flight. -/
theorem selected_to_ideal (noise : PMF (ZMod q)) (ok : P.NormalOnSupport noise)
    (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (tests : ∀ A, P.TestClass A) {εcmp εsnd εzk : ℝ}
    (secure : ∀ A, Satisfies (relation (P.primitives A)) (P.scheme A) (tests A) εcmp εsnd εzk)
    (admitted : ∀ A mr (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness ((P.trialAt schedules A mr s).soundnessTest 0)) :
    |P.output noise .selected - P.output noise .extracted| ≤ εsnd := by
  simp only [output_fixed_mr, ← expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty fun A _ => ?_)
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty fun mr _ => ?_)
  apply average_gap_support
  intro zero hz
  apply average_gap_support
  intro one ho
  have sampled : ∀ j, label false zero one j ∈ (seedLaw noise).support := by
    intro j
    cases j <;> assumption
  exact P.fixed_gap schedules shape noise ok correct A mr _ sampled (tests A) (secure A)
    (admitted A mr _ sampled)

/-- The complete finite corrupt-sender comparison. The LWE cost is the advantage of
the explicit single-sample reduction against the real normal and uniform laws. -/
theorem honest_to_extracted (noise : PMF (ZMod q)) (queries : ℕ)
    (budget : ∀ A, MeasuredQueries.queries (P.before A) ≤ queries)
    (ok : P.NormalOnSupport noise) (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (tests : ∀ A, P.TestClass A) {εcmp εsnd εzk : ℝ}
    (secure : ∀ A, Satisfies (relation (P.primitives A)) (P.scheme A) (tests A) εcmp εsnd εzk)
    (admitted : ∀ A mr (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness ((P.trialAt schedules A mr s).soundnessTest 0)) :
    |P.experiment.rawAccept noise - P.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss q N queries + advantage noise (P.experiment.reduction noise) + εsnd := by
  have pre := P.experiment.raw_to_labelled noise queries budget
  rw [P.labelledNormal_eq] at pre
  exact (abs_sub_le _ (P.output noise .selected) _).trans (add_le_add pre
    (P.selected_to_ideal schedules shape noise ok correct tests secure admitted))

/-- If the quantum decision circuit implements the reduction within pointwise error η,
a single application of the resource-bounded LWE hypothesis suffices. -/
theorem honest_to_extracted_within (noise : PMF (ZMod q)) (queries : ℕ)
    (cap : ∀ A, MeasuredQueries.queries (P.before A) ≤ queries)
    (ok : P.NormalOnSupport noise) (correct : ∀ A, ChallengeCorrect (P.primitives A))
    (tests : ∀ A, P.TestClass A) {εcmp εsnd εzk : ℝ}
    (secure : ∀ A, Satisfies (relation (P.primitives A)) (P.scheme A) (tests A) εcmp εsnd εzk)
    (admitted : ∀ A mr (s : Seeds q N n), (∀ j, s j ∈ (seedLaw noise).support) →
      (tests A).soundness ((P.trialAt schedules A mr s).soundnessTest 0))
    {O : LocalUC.Oracle} {security : ℕ} (encode : Challenge q N n ↪ List Bool)
    (inputLength : ℕ) (budget : Cslib.Quantum.OracleCircuit.Resources) {εlwe η : ℝ}
    (lwe : DecisionWithin O security encode noise inputLength budget εlwe)
    (test : NativeTest O security) (cost : test.within encode inputLength budget)
    (implementation : ∀ c, |P.experiment.reduction noise c - test.score encode c| ≤ η) :
    |P.experiment.rawAccept noise - P.output noise .extracted| ≤
      SenderLWE.Replay.firstFlightLoss q N queries + (εlwe + 2 * η) + εsnd := by
  have pre := P.experiment.raw_to_labelled_within noise queries cap encode inputLength budget
    lwe test cost implementation
  rw [P.labelledNormal_eq] at pre
  exact (abs_sub_le _ (P.output noise .selected) _).trans (add_le_add pre
    (P.selected_to_ideal schedules shape noise ok correct tests secure admitted))


end Protocol
end EchoOT.SenderBound
