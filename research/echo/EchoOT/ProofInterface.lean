module

public import EchoOT.MeasuredQueries
public import EchoOT.Real
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Generic proof experiments for the second Echo OT flight

The session and setup are fixed. The MR19 and proof tables are independently uniform.
The algorithms for the classical proof ports use finite oracle programs with private tapes.
The quantum caller makes coherent reads and retains its workspace across measured messages.
On the simulation path the proof program can write to its local proof table, and all later
reads use that current table.

These are finite semantic experiments. A circuit lowering needs to preserve the probabilities,
the session and domain encodings, and the workspace handed from one activation to the next.
It also needs to charge proof-program work, queries and the complete running time of the joint
caller, including the prefix and the continuation. A finite schedule or oracle program by itself
does not supply a polynomial-time bound.
-/

public section

namespace EchoOT.ProofInterface

open Cslib.Quantum Finset
open scoped BigOperators ENNReal NNReal

/-- The shape and canonical types of statements and witnesses are fixed by the session.
The relation checks both exact ciphertexts against the supplied common challenge and coins. -/
abbrev Statement {K : Type} (P : Real.Primitives K) :=
  Real.Branches K × Real.Branches K × Real.Branches P.ChallengeCipher

abbrev Witness {K : Type} (P : Real.Primitives K) :=
  P.Challenge × Real.Branches P.ChallengeCoins

@[expose] def relation {K : Type} (P : Real.Primitives K) (I : Statement P) (w : Witness P) : Prop :=
  ∀ b, I.2.2 b = P.encC (I.2.1 b) w.1 (w.2 b)

/-- Existence of a witness, independent of the choice of proof system. -/
@[expose] def language {I W : Type} (valid : I → W → Prop) (i : I) : Prop :=
  ∃ w, valid i w

theorem language_iff_openings {K : Type}
    (P : Real.Primitives K) (I : Statement P) :
    language (relation P) I ↔ ∃ (r : P.Challenge) (Y : Real.Branches P.ChallengeCoins),
      ∀ b, I.2.2 b = P.encC (I.2.1 b) r (Y b) := by
  simp only [language, relation, Prod.exists]

/-- A proof request on the comparison path carries its witness and a relation certificate. -/
abbrev TrueRequest {I W : Type} (valid : I → W → Prop) :=
  { req : I × W // valid req.1 req.2 }

@[expose] def honestRequest {K : Type} [AddCommGroup K] (P : Real.Primitives K)
    (t : Real.Branches K) (σ : Real.SenderTape P) : TrueRequest (relation P) :=
  ⟨((t, Real.keys P t, Real.challengeCiphertexts P t σ), (σ.challenge, σ.challengeCoins)),
    fun _ => rfl⟩

/-- The write permission is part of the program's type. Only sampled read answers can
influence a branch; the program does not receive the table as an ordinary input. -/
inductive Action (A V : Type) (write : Bool) (X : Type) where
  | done (out : X)
  | read (address : A) (next : V → Action A V write X)
  | program (permit : write = true) (address : A) (value : V) (next : Action A V write X)

namespace Action

variable {A V X : Type} {write : Bool} [DecidableEq A]

@[expose] def run (H : A → V) : Action A V write X → X × (A → V)
  | .done x => (x, H)
  | .read a next => run H (next (H a))
  | .program _ a v next => run (Function.update H a v) next

theorem run_readOnly (p : Action A V false X) (H : A → V) : (p.run H).2 = H := by
  induction p with
  | done => rfl
  | read a next ih => exact ih (H a)
  | program permit => cases permit

end Action

/-- The classical prover and verifier read the proof oracle. One simulator and its private
tape law are fixed before the caller is selected. Its total output on typed statements
does not require a witness or a certificate of truth. -/
structure Scheme (A V I W Proof ProverTape SimTape : Type) where
  prove : I → W → ProverTape → Action A V false Proof
  verify : I → Proof → Action A V false Bool
  simulate : I → SimTape → Action A V true Proof
  proverTape : PMF ProverTape
  simTape : PMF SimTape

section RealAdapter

variable {K A V ProverTape SimTape Proof : Type} [DecidableEq A] (P : Real.Primitives K)
  (S : Scheme A V (Statement P) (Witness P) Proof ProverTape SimTape)

/-- Install the read-only algorithms in the real endpoint for the current proof table. -/
@[expose] def withProof (H : A → V) : Real.Primitives K :=
  { P with
    Proof := Proof
    ProofCoins := ProverTape
    prove := fun t p c r Y ρ => ((S.prove (t, p, c) (r, Y) ρ).run H).1
    verify := fun t p c π => ((S.verify (t, p, c) π).run H).1 }

instance [DecidableEq P.Challenge] (H : A → V) : DecidableEq (withProof P S H).Challenge :=
  ‹DecidableEq P.Challenge›

theorem real_proofFor [AddCommGroup K] (H : A → V) (t : Real.Branches K)
    (σ : Real.SenderTape (withProof P S H)) :
    Real.proofFor (withProof P S H) t σ =
      ((S.prove (t, Real.keys (withProof P S H) t,
        Real.challengeCiphertexts (withProof P S H) t σ)
        (σ.challenge, σ.challengeCoins) σ.proofCoins).run H).1 := by
  rw [Real.proofFor_eq]
  rfl

/-- Public verification at the real receiver interprets the proof program with the
same current table, including after a simulator write. -/
theorem real_verify (H : A → V) (I : Statement P) (π : Proof) :
    (withProof P S H).verify I.1 I.2.1 I.2.2 π = ((S.verify I π).run H).1 := rfl

/-- After the received addresses have passed the distinctness check, the native sender
issues the exact statement and proof consumed by the proof experiment. -/
theorem real_sender_packet [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
    (H : A → V) (t : Real.Branches K) (σ : Real.SenderTape (withProof P S H))
    (offer : Option (Real.Branches (withProof P S H).Message)) (distinct : t false ≠ t true) :
    let P' := withProof P S H
    let request := honestRequest P' t σ
    (Real.senderStep P' σ (.waitAddresses offer) (.incoming (.addresses t))).1 =
      .send (.challenge request.val.1.2.2
        ((S.prove request.val.1 request.val.2 σ.proofCoins).run H).1) := by
  dsimp only
  rw [Real.distinct_addresses_accepted _ _ _ _ distinct, real_proofFor]
  rfl

end RealAdapter

/-- One session's independent MR19 and proof tables. The coproduct of the two address
types tags the public domains. Only the public read gate uses their joint encoding. -/
abbrev Tables (K A V : Type) := (K → K) × (A → V)

namespace Tables

variable {K A V X : Type} {width : ℕ} {write : Bool}

@[expose] def encode (H : Tables K A V) (mr : K ↪ BitVec width) (proof : V ↪ BitVec width) :
    K ⊕ A → BitVec width :=
  Sum.elim (mr ∘ H.1) (proof ∘ H.2)

@[expose] def run [DecidableEq A] (H : Tables K A V) (p : Action A V write X) :
    X × Tables K A V :=
  let (x, proofTable) := p.run H.2
  (x, (H.1, proofTable))

theorem run_mr [DecidableEq A] (H : Tables K A V) (p : Action A V write X) :
    (H.run p).2.1 = H.1 := by
  simp [run]

theorem run_readOnly [DecidableEq A] (H : Tables K A V) (p : Action A V false X) :
    (H.run p).2 = H := by
  simp [run, Action.run_readOnly]

end Tables

/-- Install both current tables at the classical OT endpoints. The MR19 component is
separate from the proof oracle used by the prover and public verifier. -/
@[expose] def withTables {K A V ProverTape SimTape Proof : Type} [DecidableEq A]
    (P : Real.Primitives K) (S : Scheme A V (Statement P) (Witness P) Proof ProverTape SimTape)
    (H : Tables K A V) : Real.Primitives K :=
  { withProof P S H.2 with H := H.1 }

instance {K A V ProverTape SimTape Proof : Type} [DecidableEq A] (P : Real.Primitives K)
    [DecidableEq P.Challenge]
    (S : Scheme A V (Statement P) (Witness P) Proof ProverTape SimTape) (H : Tables K A V) :
    DecidableEq (withTables P S H).Challenge :=
  ‹DecidableEq P.Challenge›

/-- The actual verification call binds the two current MR19-derived keys and the exact
received ciphertexts before running the verifier against the current proof table. -/
theorem withTables_verify {K A V ProverTape SimTape Proof : Type} [AddCommGroup K]
    [DecidableEq A] (P : Real.Primitives K)
    (S : Scheme A V (Statement P) (Witness P) Proof ProverTape SimTape)
    (H : Tables K A V) (t : Real.Branches K) (c : Real.Branches P.ChallengeCipher) (π : Proof) :
    let P' := withTables P S H
    P'.verify t (Real.keys P' t) c π =
      ((S.verify (t, fun b => t b + H.1 (t (!b)), c) π).run H.2).1 := rfl

/-- A split statement and a true statement use the same call and tape law. -/
@[expose] def simulateOn {K A V I W Proof ProverTape SimTape : Type} [DecidableEq A]
    (S : Scheme A V I W Proof ProverTape SimTape) (H : Tables K A V) (i : I)
    (tape : SimTape) : Proof × Tables K A V :=
  H.run (S.simulate i tape)

theorem simulateOn_mr {K A V I W Proof ProverTape SimTape : Type} [DecidableEq A]
    (S : Scheme A V I W Proof ProverTape SimTape) (H : Tables K A V) (i : I)
    (tape : SimTape) : (simulateOn S H i tape).2.1 = H.1 :=
  Tables.run_mr _ _

section FiniteGames

variable {K A V I W Proof ProverTape SimTape Z M N : Type} {width : ℕ}
variable [Fintype K] [DecidableEq K] [Nonempty K] [Fintype A] [DecidableEq A]
  [Fintype V] [Nonempty V] [Fintype Z] [Fintype M] [Fintype N]

abbrev Workspace (K A Z : Type) (width : ℕ) [Fintype K] [Fintype A] [Fintype Z] :=
  Hybrid.Registers (K ⊕ A) width Z

/-- The normalized initial workspace is independent of the fresh tables. A fixed quantum
auxiliary state can include an entangled reference register in the workspace. -/
structure Prefix (K A V Z M : Type) (width : ℕ)
    [Fintype K] [Fintype A] [Fintype Z] [Fintype M] where
  mr : K ↪ BitVec width
  proof : V ↪ BitVec width
  schedule : MeasuredQueries.Schedule (K ⊕ A) width Z M
  state : Workspace K A Z width
  normalized : ‖state‖ = 1

namespace Prefix

@[expose] noncomputable def branch (pre : Prefix K A V Z M width)
    (H : Tables K A V) (m : M) : Workspace K A Z width :=
  MeasuredQueries.branch (H.encode pre.mr pre.proof) pre.state pre.schedule m

omit [DecidableEq K] [Nonempty K] [DecidableEq A] [Fintype V] [Nonempty V] in
theorem branch_total (pre : Prefix K A V Z M width) (H : Tables K A V) :
    ∑ m, ‖pre.branch H m‖ ^ 2 = 1 := by
  simp only [Prefix.branch, MeasuredQueries.branch_total, pre.normalized, one_pow]

end Prefix

/-- Each fixed public input chooses later activations, which then also branch on their
own measured messages. Any verification and other oracle use in these activations runs
through the current public read gate. The observer can continue after a skipped proof. -/
structure Continuation (K A Z M N I Proof : Type) (width : ℕ)
    [Fintype K] [Fintype A] [Fintype Z] [Fintype N] where
  schedule : M → Option (I × Proof) → MeasuredQueries.Schedule (K ⊕ A) width Z N
  accepts : M → Option (I × Proof) → N → Finset (MeasuredQueries.Basis (K ⊕ A) width Z)

namespace Continuation

@[expose] noncomputable def accept (tail : Continuation K A Z M N I Proof width)
    (H : K ⊕ A → BitVec width) (m : M) (packet : Option (I × Proof))
    (ψ : Workspace K A Z width) : ℝ :=
  ∑ n, measureProb (MeasuredQueries.branch H ψ (tail.schedule m packet) n)
    (tail.accepts m packet n)

omit [DecidableEq K] [Nonempty K] [DecidableEq A] [Fintype M] in
theorem accept_bounds (tail : Continuation K A Z M N I Proof width)
    (H : K ⊕ A → BitVec width) (m : M) (packet : Option (I × Proof))
    (ψ : Workspace K A Z width) :
    0 ≤ tail.accept H m packet ψ ∧ tail.accept H m packet ψ ≤ ‖ψ‖ ^ 2 := by
  constructor
  · exact sum_nonneg fun _ _ => measureProb_nonneg _ _
  · calc
      _ ≤ ∑ n, ‖MeasuredQueries.branch H ψ (tail.schedule m packet) n‖ ^ 2 :=
        sum_le_sum fun _ _ => (measureProb_le_measureProb_univ _ _).trans_eq
          (measureProb_univ _)
      _ = _ := MeasuredQueries.branch_total _ _ _

end Continuation

/-- A finite expectation over private random tapes. An outer such expectation can also
sample setup and auxiliary advice independently of the fresh tables. -/
@[expose] noncomputable def average {X : Type} [Fintype X] (draw : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x, (draw x).toReal * f x

theorem average_const {X : Type} [Fintype X] (draw : PMF X) (a : ℝ) :
    average draw (fun _ => a) = a := by
  have total : (∑ x, draw x) = 1 := by simpa only [tsum_fintype] using draw.tsum_coe
  have realTotal : ∑ x, (draw x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => draw.apply_ne_top x), total, ENNReal.toReal_one]
  rw [average, ← sum_mul, realTotal, one_mul]

theorem average_mono {X : Type} [Fintype X] (draw : PMF X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : average draw f ≤ average draw g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

/-- Fix a tape before either experiment and then average over its common distribution.
This applies to a trusted tape used to prepare the witness and resume the honest process. -/
theorem average_gap_le {X : Type} [Fintype X] (draw : PMF X) {f g : X → ℝ} {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ ε) : |average draw f - average draw g| ≤ ε := by
  calc
    _ = |∑ x, (draw x).toReal * (f x - g x)| := by
      simp only [average, mul_sub, sum_sub_distrib]
    _ ≤ ∑ x, (draw x).toReal * |f x - g x| := by
      simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        abs_sum_le_sum_abs (fun x => (draw x).toReal * (f x - g x)) univ
    _ ≤ _ := by
      rw [← average_const draw ε]
      exact average_mono draw h

/-- Replacing one sampled tape changes any conditional acceptance probability in
`[0,1]` by at most the total variation distance of the two tape laws. -/
theorem average_close {X : Type} [Fintype X] {μ ν : PMF X} {ε : ℝ≥0}
    (close : Cslib.Probability.CloseTo μ ν ε) (f : X → ℝ)
    (nonneg : ∀ x, 0 ≤ f x) (bounded : ∀ x, f x ≤ 1) :
    |average μ f - average ν f| ≤ (ε : ℝ) := by
  have oneSide {a b : PMF X} (h : Cslib.Probability.CloseTo a b ε) :
      average a f - average b f ≤ (ε : ℝ) := by
    have finite (x : X) : a x - b x ≠ ⊤ := ne_top_of_le_ne_top (a.apply_ne_top x) tsub_le_self
    have pointwise (x : X) :
        (a x).toReal - (b x).toReal ≤ (a x - b x).toReal := by
      have le := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨b.apply_ne_top x, finite x⟩)
        (le_add_tsub : a x ≤ b x + (a x - b x))
      rw [ENNReal.toReal_add (b.apply_ne_top x) (finite x)] at le
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using le)
    have dist : (∑ x, (a x - b x)) ≤ (ε : ℝ≥0∞) := by
      simpa only [tsum_fintype] using Cslib.Probability.closeTo_iff_tsum_tsub_le.mp h
    calc
      _ = ∑ x, ((a x).toReal - (b x).toReal) * f x := by
        simp only [average, sub_mul, sum_sub_distrib]
      _ ≤ ∑ x, (a x - b x).toReal := sum_le_sum fun x _ =>
        (mul_le_mul_of_nonneg_right (pointwise x) (nonneg x)).trans
          (mul_le_of_le_one_right ENNReal.toReal_nonneg (bounded x))
      _ = (∑ x, (a x - b x)).toReal := (ENNReal.toReal_sum fun x _ => finite x).symm
      _ ≤ _ := ENNReal.toReal_mono ENNReal.coe_ne_top dist
  exact abs_le.mpr ⟨by linarith [oneSide close.symm], oneSide close⟩

private theorem average_probability {X : Type} [Fintype X] (draw : PMF X) {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ average draw f ∧ average draw f ≤ 1 :=
  ⟨(average_const draw 0).symm.le.trans (average_mono draw fun x => (h x).1),
    (average_mono draw fun x => (h x).2).trans (average_const draw 1).le⟩

namespace Experiment

/-- Exact probability obtained by summing the measured histories at each pair of
tables, then averaging those independently sampled tables. -/
@[expose] noncomputable def score (pre : Prefix K A V Z M width)
    (observe : Tables K A V → M → Workspace K A Z width → ℝ) : ℝ :=
  𝔼 H : Tables K A V, ∑ m, observe H m (pre.branch H m)

theorem score_bounds (pre : Prefix K A V Z M width)
    (observe : Tables K A V → M → Workspace K A Z width → ℝ)
    (bounds : ∀ H m ψ, 0 ≤ observe H m ψ ∧ observe H m ψ ≤ ‖ψ‖ ^ 2) :
    0 ≤ score pre observe ∧ score pre observe ≤ 1 := by
  constructor
  · exact expect_nonneg fun _ _ => sum_nonneg fun _ _ => (bounds _ _ _).1
  · exact expect_le (a := (1 : ℝ)) univ_nonempty fun H _ =>
      (sum_le_sum fun m _ => (bounds H m (pre.branch H m)).2).trans_eq (pre.branch_total H)

variable {valid : I → W → Prop}

/-- A skipped request leaves the table intact. An issued request returns the public
statement and proof for the continuation. -/
@[expose] def issue (prove : I → W → Action A V write Proof)
    (H : Tables K A V) (req : Option (TrueRequest valid)) :
    Option (I × Proof) × Tables K A V :=
  match req with
  | none => (none, H)
  | some r =>
    let (π, current) := H.run (prove r.val.1 r.val.2)
    (some (r.val.1, π), current)

omit [Fintype K] [DecidableEq K] [Nonempty K] [Fintype A] [Fintype V] [Nonempty V] in
theorem issue_readOnly (prove : I → W → Action A V false Proof)
    (H : Tables K A V) (req : Option (TrueRequest valid)) : (issue prove H req).2 = H := by
  cases req with
  | none => rfl
  | some r => exact Tables.run_readOnly ..

/-- Shared proof-switch game. The proof's private tape is drawn independently of the
oracle and the live prefix. Its output and the post-proof oracle feed the same continuation
on the same retained prefix branch. -/
@[expose] noncomputable def proofGame {Tape : Type} [Fintype Tape] (draw : PMF Tape)
    (prove : I → W → Tape → Action A V write Proof) (pre : Prefix K A V Z M width)
    (select : M → Option (TrueRequest valid)) (tail : Continuation K A Z M N I Proof width) :
    ℝ :=
  average draw fun tape =>
    score pre fun H m ψ =>
      let (packet, current) := issue (fun i w => prove i w tape) H (select m)
      tail.accept (current.encode pre.mr pre.proof) m packet ψ

theorem proofGame_bounds {Tape : Type} [Fintype Tape] (draw : PMF Tape)
    (prove : I → W → Tape → Action A V write Proof) (pre : Prefix K A V Z M width)
    (select : M → Option (TrueRequest valid)) (tail : Continuation K A Z M N I Proof width) :
    0 ≤ proofGame draw prove pre select tail ∧ proofGame draw prove pre select tail ≤ 1 := by
  have h (tape : Tape) := score_bounds pre
    (fun H m ψ =>
      let (packet, current) := issue (fun i w => prove i w tape) H (select m)
      tail.accept (current.encode pre.mr pre.proof) m packet ψ)
    (fun H m ψ => tail.accept_bounds _ _ _ _)
  exact average_probability draw h

variable (S : Scheme A V I W Proof ProverTape SimTape)

@[expose] noncomputable def realZK [Fintype ProverTape]
    (pre : Prefix K A V Z M width) (select : M → Option (TrueRequest valid))
    (tail : Continuation K A Z M N I Proof width) : ℝ :=
  proofGame S.proverTape S.prove pre select tail

@[expose] noncomputable def simulatedZK [Fintype SimTape]
    (pre : Prefix K A V Z M width) (select : M → Option (TrueRequest valid))
    (tail : Continuation K A Z M N I Proof width) : ℝ :=
  proofGame S.simTape (fun i _ => S.simulate i) pre select tail

@[expose] noncomputable def zkGap [Fintype ProverTape] [Fintype SimTape]
    (pre : Prefix K A V Z M width) (select : M → Option (TrueRequest valid))
    (tail : Continuation K A Z M N I Proof width) : ℝ :=
  |realZK S pre select tail - simulatedZK S pre select tail|

/-- Completeness error for honestly generated requests. A prefix without an issued
proof contributes zero. The selector can depend on preceding measured messages. -/
@[expose] noncomputable def completenessError [Fintype ProverTape]
    (pre : Prefix K A V Z M width) (select : M → Option (TrueRequest valid)) : ℝ :=
  average S.proverTape fun tape =>
    score pre fun H m ψ =>
      match select m with
      | none => 0
      | some r =>
        let π := ((S.prove r.val.1 r.val.2 tape).run H.2).1
        if ((S.verify r.val.1 π).run H.2).1 then 0 else ‖ψ‖ ^ 2

/-- Adaptive soundness error. The caller selects the statement and proof after the
measured prefix. The winning event is acceptance on a statement outside the language. -/
@[expose] noncomputable def soundnessError
    (pre : Prefix K A V Z M width) (submit : M → Option (I × Proof)) : ℝ := by
  classical
  exact score pre fun H m ψ =>
    match submit m with
    | none => 0
    | some (i, π) =>
      if ((S.verify i π).run H.2).1 = true ∧ ¬ language valid i then ‖ψ‖ ^ 2 else 0

theorem completenessError_bounds [Fintype ProverTape]
    (pre : Prefix K A V Z M width) (select : M → Option (TrueRequest valid)) :
    0 ≤ completenessError S pre select ∧ completenessError S pre select ≤ 1 := by
  have h (tape : ProverTape) := score_bounds pre
    (fun H m ψ =>
      match select m with
      | none => 0
      | some r =>
        let π := ((S.prove r.val.1 r.val.2 tape).run H.2).1
        if ((S.verify r.val.1 π).run H.2).1 then 0 else ‖ψ‖ ^ 2)
    (fun H m ψ => by
      cases select m with
      | none => simp
      | some r => dsimp only; split <;> simp)
  exact average_probability S.proverTape h

theorem soundnessError_bounds (pre : Prefix K A V Z M width) (submit : M → Option (I × Proof)) :
    0 ≤ soundnessError (valid := valid) S pre submit ∧
      soundnessError (valid := valid) S pre submit ≤ 1 := by
  unfold soundnessError
  refine score_bounds pre _ fun H m ψ => ?_
  cases submit m with
  | none => simp
  | some pkt =>
    obtain ⟨i, π⟩ := pkt
    simp only
    split <;> simp

end Experiment

end FiniteGames

section Assumptions

variable {K A V I W Proof ProverTape SimTape : Type} {width : ℕ}
variable [Fintype K] [Fintype A]

structure CompletenessTest (K A V I W Z M : Type) (width : ℕ) (valid : I → W → Prop)
    [Fintype K] [Fintype A] [Fintype Z] [Fintype M] where
  pre : Prefix K A V Z M width
  select : M → Option (TrueRequest valid)

structure SoundnessTest (K A V I Proof Z M : Type) (width : ℕ)
    [Fintype K] [Fintype A] [Fintype Z] [Fintype M] where
  pre : Prefix K A V Z M width
  submit : M → Option (I × Proof)

structure ZeroKnowledgeTest (K A V I W Proof Z M N : Type) (width : ℕ)
    (valid : I → W → Prop) [Fintype K] [Fintype A] [Fintype Z] [Fintype M] [Fintype N]
    extends CompletenessTest K A V I W Z M width valid where
  tail : Continuation K A Z M N I Proof width

/-- Admissibility comes from the computational model used to lower the observer into
the finite game. Each admitted test must account for its prefix, its classical codecs and
selection functions, and, for zero knowledge, the continuation. -/
structure Admissible (K A V I W Proof : Type) (width : ℕ) (valid : I → W → Prop)
    [Fintype K] [Fintype A] where
  completeness : ∀ {Z M : Type} [Fintype Z] [Fintype M],
    CompletenessTest K A V I W Z M width valid → Prop
  soundness : ∀ {Z M : Type} [Fintype Z] [Fintype M],
    SoundnessTest K A V I Proof Z M width → Prop
  zeroKnowledge : ∀ {Z M N : Type} [Fintype Z] [Fintype M] [Fintype N],
    ZeroKnowledgeTest K A V I W Proof Z M N width valid → Prop

/-- An information-theoretic test class that bounds the scheduled oracle calls and
allows arbitrary computation between them. The zero-knowledge cap covers the prefix
and the longest continuation, taking the bound over every public history and packet.
Using this class imposes a stronger hypothesis than restricting to efficient testers
with those query budgets. The scheme's own calls and runtime need separate bounds. -/
@[expose] def Admissible.queryBudgets (valid : I → W → Prop) (qCmp qSnd qZk : ℕ) :
    Admissible K A V I W Proof width valid where
  completeness := fun test => MeasuredQueries.queries test.pre.schedule ≤ qCmp
  soundness := fun test => MeasuredQueries.queries test.pre.schedule ≤ qSnd
  zeroKnowledge := fun test => ∀ m packet,
    MeasuredQueries.queries test.pre.schedule +
      MeasuredQueries.queries (test.tail.schedule m packet) ≤ qZk

variable [DecidableEq K] [Nonempty K] [DecidableEq A] [Fintype V] [Nonempty V]
  [Fintype ProverTape] [Fintype SimTape]

/-- One fixed proof system and one fixed simulator satisfy the three bounds against
the admitted tests. A parameterized theorem must separately bound the cost of the
scheme and establish that the reduction's test family is admitted. -/
structure Satisfies (valid : I → W → Prop)
    (S : Scheme A V I W Proof ProverTape SimTape)
    (tests : Admissible K A V I W Proof width valid) (εcmp εsnd εzk : ℝ) : Prop where
  completeness : ∀ {Z M : Type} [Fintype Z] [Fintype M]
    (test : CompletenessTest K A V I W Z M width valid), tests.completeness test →
      Experiment.completenessError S test.pre test.select ≤ εcmp
  soundness : ∀ {Z M : Type} [Fintype Z] [Fintype M]
    (test : SoundnessTest K A V I Proof Z M width), tests.soundness test →
      Experiment.soundnessError (valid := valid) S test.pre test.submit ≤ εsnd
  zeroKnowledge : ∀ {Z M N : Type} [Fintype Z] [Fintype M] [Fintype N]
    (test : ZeroKnowledgeTest K A V I W Proof Z M N width valid), tests.zeroKnowledge test →
      Experiment.zkGap S test.pre test.select test.tail ≤ εzk

end Assumptions

section Runtime

open Cslib Turing.MultiTapeTM

/-- The next instruction exposed by a proof program to the oracle driver. -/
inductive Instruction (A V X : Type) where
  | done (out : X)
  | read (address : A)
  | program (address : A) (value : V)
  | invalid

/-- Replay a program's own oracle transcript to obtain its next instruction.
A read contributes `some answer` and a write contributes `none` after acknowledgment. -/
@[expose] def Action.next {A V X : Type} {write : Bool} :
    Action A V write X → List (Option V) → Instruction A V X
  | .done x, [] => .done x
  | .read a _, [] => .read a
  | .program _ a v _, [] => .program a v
  | .read _ step, some v :: log => (step v).next log
  | .program _ _ _ step, none :: log => step.next log
  | _, _ => .invalid

/-- A worst-case count includes all read and programming actions, with one step
charged for each on every permitted answer path. -/
@[expose] def Action.within {A V X : Type} {write : Bool} :
    Action A V write X → ℕ → Prop
  | .done _, _ => True
  | .read _ _, 0 => False
  | .program _ _ _ _, 0 => False
  | .read _ step, budget + 1 => ∀ v, (step v).within budget
  | .program _ _ _ step, budget + 1 => step.within budget

/-- Names and encodings of the proof family's primitive ports. Fix these public codecs
as part of the protocol before certifying implementations. Concrete implementations of
the codecs must agree with the encodings at the oracle and protocol ports and meet
those ports' runtime bounds. -/
structure Codecs (Setup A V I W Proof ProverTape SimTape : ℕ → Type) where
  setup : ∀ n, Setup n ↪ List Bool
  address : ∀ n, A n ↪ List Bool
  value : ∀ n, V n ↪ List Bool
  statement : ∀ n, I n ↪ List Bool
  witness : ∀ n, W n ↪ List Bool
  proof : ∀ n, Proof n ↪ List Bool
  proverTape : ∀ n, ProverTape n ↪ List Bool
  simTape : ∀ n, SimTape n ↪ List Bool

/-- Frame a parameter-dependent word with the unary security parameter. -/
@[expose] def encodeIndexed {X : ℕ → Type} (encode : ∀ n, X n ↪ List Bool) :
    (Σ n, X n) ↪ List Bool :=
  let asPair : (Σ n, X n) ↪ ℕ × List Bool :=
    ⟨fun x => (x.1, encode x.1 x.2), by
      rintro ⟨n, x⟩ ⟨m, y⟩ eq
      have sameParameter : n = m := congrArg Prod.fst eq
      subst m
      have sameValue : x = y := (encode n).injective (congrArg Prod.snd eq)
      cases sameValue
      rfl⟩
  asPair.trans (encPair encUnary encBits)

/-- Instruction tags come from the sum and option encodings. The payloads use the
public answer, address and result codecs. -/
@[expose] def Instruction.encode {A V X : Type} (address : A ↪ List Bool)
    (value : V ↪ List Bool) (result : X ↪ List Bool) : Instruction A V X ↪ List Bool :=
  let tagged : Instruction A V X ↪ Option (X ⊕ A ⊕ (A × V)) :=
    ⟨fun
      | .invalid => none
      | .done x => some (.inl x)
      | .read a => some (.inr (.inl a))
      | .program a v => some (.inr (.inr (a, v))), by
      intro i j eq
      cases i <;> cases j <;> simp_all⟩
  tagged.trans (encOption (encSum result (encSum address (encPair address value))))

/-- A transcript is a length-framed list of tagged read answers and write
acknowledgments. Its encoding is independent of the proof program it records. -/
abbrev encodeActionInput {Input V : ℕ → Type} (input : ∀ n, Input n ↪ List Bool)
    (value : ∀ n, V n ↪ List Bool) : (Σ n, Input n × List (Option (V n))) ↪ List Bool :=
  encodeIndexed fun n => encPair (input n) (encList (encOption (value n)))

/-- One native polynomial-time machine computes the next action on the encoded
inputs and reply transcript at every security parameter. The input-length bound
uses the longest allowed transcript, and the action bound charges every write and read.
The surrounding oracle driver must use these encodings and account for their conversion
at the protocol ports. -/
structure UniformAction {A V Input X : ℕ → Type} {write : Bool}
    (input : ∀ n, Input n ↪ List Bool) (address : ∀ n, A n ↪ List Bool)
    (value : ∀ n, V n ↪ List Bool) (result : ∀ n, X n ↪ List Bool)
    (make : ∀ n, Input n → Action (A n) (V n) write (X n)) where
  actions : ℕ → ℕ
  inputLength : ℕ → ℕ
  actions_polynomial : PolynomiallyBounded actions
  inputLength_polynomial : PolynomiallyBounded inputLength
  halts : ∀ n x, (make n x).within (actions n)
  inputLength_le : ∀ n x log, log.length ≤ actions n →
    (encodeActionInput input value ⟨n, x, log⟩).length ≤ inputLength n
  computable : ComputableInPolyTime
    (fun (arg : Σ n, Input n × List (Option (V n))) =>
      ⟨arg.1, (make arg.1 arg.2.1).next arg.2.2⟩) (encodeActionInput input value)
    (encodeIndexed fun n => Instruction.encode (address n) (value n) (result n))

/-- A uniform circuit samples a typed tape law within the declared statistical error
at every encoded public setup. The sampler starts with no private quantum input and uses
a constant zero oracle. An exact sampler can use the specified law and error zero. -/
structure UniformTape {Setup Tape : ℕ → Type}
    (setupCode : ∀ n, Setup n ↪ List Bool) (tapeCode : ∀ n, Tape n ↪ List Bool)
    (law : ∀ n, Setup n → PMF (Tape n)) (error : ℕ → ℝ≥0) where
  circuit : UniformOracleCircuitFamily
  sampled : ∀ n, Setup n → PMF (Tape n)
  setupLength : ℕ → ℕ
  setupLength_polynomial : PolynomiallyBounded setupLength
  setupLength_le : ∀ n s, (setupCode n s).length ≤ setupLength n
  noQuantumInput : ∀ n s, (circuit.description n (setupCode n s).length).quantumInputWidth = 0
  outputLaw : ∀ n s ψ (unit : ‖ψ‖ = 1),
    circuit.output n (setupCode n s) (fun _ _ => false) ψ unit = (sampled n s).map (tapeCode n)
  close : ∀ n s, Cslib.Probability.CloseTo (sampled n s) (law n s) (error n)

/-- The sampler's error is charged once for a single proof-tape draw. The experiment
with the specified law remains the reference bound. -/
theorem UniformTape.average_error {Setup Tape : ℕ → Type}
    {setupCode : ∀ n, Setup n ↪ List Bool} {tapeCode : ∀ n, Tape n ↪ List Bool}
    {law : ∀ n, Setup n → PMF (Tape n)} {error : ℕ → ℝ≥0}
    (sampler : UniformTape setupCode tapeCode law error) (n : ℕ) (s : Setup n)
    [Fintype (Tape n)] (f : Tape n → ℝ) (nonneg : ∀ x, 0 ≤ f x) (bounded : ∀ x, f x ≤ 1) :
    |average (sampler.sampled n s) f - average (law n s) f| ≤ (error n : ℝ) :=
  average_close (sampler.close n s) f nonneg bounded

/-- Implementation evidence for the entire proof family, with public setup as an input.
This certificate is separate from the security bounds in `Satisfies`. It covers the
encoded proof algorithms and their private tape samplers with quantified errors.
The proof experiments use the specified tape laws. Matching these encodings
and read/write events to the live protocol and its quantum test class is a further
lowering obligation. -/
structure Efficient {Setup A V I W Proof ProverTape SimTape : ℕ → Type}
    (codes : Codecs Setup A V I W Proof ProverTape SimTape)
    (S : ∀ n, Setup n → Scheme (A n) (V n) (I n) (W n) (Proof n) (ProverTape n) (SimTape n))
    (proverError simError : ℕ → ℝ≥0) where
  prove : UniformAction
    (fun n => encPair (codes.setup n) (encPair (codes.statement n)
      (encPair (codes.witness n) (codes.proverTape n)))) codes.address codes.value codes.proof
    (fun n x => (S n x.1).prove x.2.1 x.2.2.1 x.2.2.2)
  verify : UniformAction
    (fun n => encPair (codes.setup n) (encPair (codes.statement n) (codes.proof n)))
    codes.address codes.value (fun _ => encBool)
    (fun n x => (S n x.1).verify x.2.1 x.2.2)
  simulate : UniformAction
    (fun n => encPair (codes.setup n) (encPair (codes.statement n) (codes.simTape n)))
    codes.address codes.value codes.proof
    (fun n x => (S n x.1).simulate x.2.1 x.2.2)
  proverTape : UniformTape codes.setup codes.proverTape (fun n x => (S n x).proverTape) proverError
  simTape : UniformTape codes.setup codes.simTape (fun n x => (S n x).simTape) simError
  proverError_negligible : Cslib.Crypto.Negligible proverError
  simError_negligible : Cslib.Crypto.Negligible simError

end Runtime

end EchoOT.ProofInterface
