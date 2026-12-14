module

public import EchoOT.AdaptiveProof
public import EchoOT.DomainQuery
public import EchoOT.LocalUC
public import EchoOT.ReceiverPrefix
public import EchoOT.SenderProgramming
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Resources
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Matrix.Mul

/-!
# One decisional LWE sample for the programmed receiver flight

The challenger supplies a uniform public matrix and one target vector. The reduction
retains the target while it runs the live prefix on that matrix. A locally generated
normal key occupies the branch selected in the prefix, and the target occupies the
opposite branch. Both continuations read the same kind of programmed table.
-/

public section

namespace EchoOT.SenderLWE

open ReceiverPrefix (Setup Key)
open ProofInterface (average)
open AdaptiveProof (average_bind average_comm average_map average_uniform)
open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Quantum
open scoped BigOperators NNReal Matrix

variable {q N n : ℕ} [Fact q.Prime]

abbrev Secret (q n : ℕ) := Fin n → ZMod q
abbrev Tape (q N n : ℕ) := Secret q n × Key q N
abbrev Seed (q N n : ℕ) := Tape q N n × Key q N
abbrev Challenge (q N n : ℕ) := Setup q N n × Key q N

@[expose] def normalKey (A : Setup q N n) (tape : Tape q N n) : Key q N :=
  (A *ᵥ tape.1) + tape.2

/-- Independent uniform secret coordinates and independent errors with the given scalar law. -/
@[expose] noncomputable def tapeLaw (noise : PMF (ZMod q)) : PMF (Tape q N n) :=
  (uniformOfFintype (Secret q n)).bind fun s => (PMF.pi (fun _ : Fin N => noise)).map (s, ·)

/-- One private normal-key tape and an independent public address. -/
@[expose] noncomputable def seedLaw (noise : PMF (ZMod q)) : PMF (Seed q N n) :=
  (tapeLaw noise).bind fun tape => (uniformOfFintype (Key q N)).map (tape, ·)

/-- The single real decisional LWE sample draws the actual public matrix once. -/
@[expose] noncomputable def normalChallenge (noise : PMF (ZMod q)) : PMF (Challenge q N n) :=
  (uniformOfFintype (Setup q N n)).bind fun A => (tapeLaw noise).map fun tape => (A, normalKey A tape)

@[expose] noncomputable def uniformChallenge : PMF (Challenge q N n) :=
  (uniformOfFintype (Setup q N n)).bind fun A => (uniformOfFintype (Key q N)).map (A, ·)

/-- A score is evaluated on the same typed challenge in the two decision experiments. -/
@[expose] noncomputable def advantage (noise : PMF (ZMod q)) (test : Challenge q N n → ℝ) : ℝ :=
  |average (normalChallenge noise) test - average uniformChallenge test|

/-- Label samples by the branch selected on the live history. -/
@[expose] def label {X : Type} (b : Bool) (selected opposite : X) : Real.Branches X :=
  fun j => if j = b then selected else opposite

@[simp] theorem label_chosen {X : Type} (b : Bool) (selected opposite : X) :
    label b selected opposite b = selected := by simp [label]

@[simp] theorem label_other {X : Type} (b : Bool) (selected opposite : X) :
    label b selected opposite (!b) = opposite := by cases b <;> simp [label]

/-- The selected bit may be fixed at any prefix history. Relabeling two independent draws
then has the same law as drawing them in label order. The sampled objects may bundle a tape
with a receiver address, so the equality retains their joint association. -/
theorem average_label_exchange {X : Type} [Fintype X] (draw : PMF X) (b : Bool)
    (f : Real.Branches X → ℝ) :
    average draw (fun selected => average draw fun opposite => f (label b selected opposite)) =
      average draw (fun zero => average draw fun one => f (label false zero one)) := by
  cases b with
  | false => rfl
  | true =>
    have turn (x y : X) : label true x y = label false y x := by funext j; cases j <;> rfl
    simp only [turn]
    exact average_comm draw draw _

section NativeAssumption

open LocalUC

/-- A native quantum test of one LWE sample. Its auxiliary state is supplied before drawing
the challenge and the independent QROM table. Its output decision is the first measured bit. -/
structure NativeTest (O : Oracle) (security : ℕ) where
  circuit : UniformOracleCircuitFamily
  adviceWidth : ℕ
  advice : Qubits adviceWidth
  normalized : ‖advice‖ = 1
  inputWidth : ∀ l, (circuit.description security l).quantumInputWidth = adviceWidth
  queryWidth : ∀ l, (circuit.description security l).queryWidth = O.addressWidth security
  responseWidth : ∀ l, (circuit.description security l).responseWidth = O.answerWidth security

variable {O : Oracle} {security : ℕ}

noncomputable def NativeTest.output (test : NativeTest O security) (word : List Bool)
    (H : O.Table security) : PMF Bool :=
  let D := test.circuit.description security word.length
  let input := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (finCongr (test.inputWidth word.length)).symm (Equiv.refl Bool))
  let aux : Qubits D.quantumInputWidth := input test.advice
  let target (a : Fin D.queryWidth → Bool) : Fin D.responseWidth → Bool :=
    let a' := a ∘ (finCongr (test.queryWidth word.length)).symm
    O.encode security a' (H a') ∘ finCongr (test.responseWidth word.length)
  (test.circuit.output security word target aux (by simp [aux, test.normalized])).map
    (fun out => out.headD false)

/-- The ordinary decision experiment samples the independent read-only QROM once. -/
noncomputable def NativeTest.score (test : NativeTest O security)
    (encode : Challenge q N n ↪ List Bool) (input : Challenge q N n) : ℝ :=
  letI := O.finite security
  letI := O.nonempty security
  average (O.sample security) fun H => (test.output (encode input) H true).toReal

/-- The bound covers every encoded challenge and separately charges native width, elementary
gates and coherent queries through the pin's resource predicate. -/
def NativeTest.within (test : NativeTest O security) (encode : Challenge q N n ↪ List Bool)
    (inputLength : ℕ) (budget : OracleCircuit.Resources) : Prop :=
  (∀ input, (encode input).length ≤ inputLength) ∧
    ∀ len ≤ inputLength, let D := test.circuit.description security len
      D.instructions.Within D.width budget

/-- A concrete prime-modulus quantum-QROM decisional LWE hypothesis. The codec, noise law,
oracle, security parameter, input cap and resource budget are fixed before the test is chosen. -/
def DecisionWithin (O : Oracle) (security : ℕ) (encode : Challenge q N n ↪ List Bool)
    (noise : PMF (ZMod q)) (inputLength : ℕ) (budget : OracleCircuit.Resources) (ε : ℝ) : Prop :=
  ∀ test : NativeTest O security, test.within encode inputLength budget →
    advantage noise (test.score encode) ≤ ε

end NativeAssumption

section Replay

open SenderProgramming

@[expose] def labelledAddresses (seeds : Real.Branches (Seed q N n)) : Real.Branches (Key q N) :=
  fun j => (seeds j).2

/-- The two programmed values are determined by the labelled public addresses and keys. -/
@[expose] def labelledUpdate {Q V : Type} (A : Setup q N n)
    (H : ProofInterface.Tables (Key q N) Q V) (seeds : Real.Branches (Seed q N n)) :
    ProofInterface.Tables (Key q N) Q V :=
  updated H (normalKey A (seeds false).1) (seeds true).2
    (seeds false).2 (normalKey A (seeds true).1)

theorem update_labelled {Q V : Type} (A : Setup q N n)
    (H : ProofInterface.Tables (Key q N) Q V) (seeds : Real.Branches (Seed q N n)) (b : Bool) :
    updated H (normalKey A (seeds b).1) (seeds (!b)).2
      (seeds b).2 (normalKey A (seeds (!b)).1) = labelledUpdate A H seeds := by
  cases b
  · rfl
  · let a := (seeds false).2
    let t := (seeds true).2
    let p := normalKey A (seeds true).1
    let u := normalKey A (seeds false).1
    change updated H p a t u = updated H u t a p
    by_cases same : t = a
    · simp [updated, same]
    · apply Prod.ext
      · funext x
        by_cases ha : x = a
        · subst x
          rw [updated_at_opposite _ _ _ _ _ same, updated_at_chosen _ _ _ _ _ (Ne.symm same)]
        · by_cases ht : x = t
          · subst x
            rw [updated_at_chosen _ _ _ _ _ same, updated_at_opposite _ _ _ _ _ (Ne.symm same)]
          · rw [updated_other _ _ _ _ _ _ ha ht, updated_other _ _ _ _ _ _ ht ha]
      · simp

omit [Fact q.Prime] in
theorem flight_labelled (seeds : Real.Branches (Seed q N n)) (b : Bool) :
    flight (some b) (seeds (!b)).2 (seeds b).2 =
      if (seeds false).2 = (seeds true).2 then .abort b else .sent b (labelledAddresses seeds) := by
  have addresses : orient b (seeds (!b)).2 (seeds b).2 = labelledAddresses seeds := by
    funext j
    cases b <;> cases j <;> rfl
  rw [flight, addresses]
  cases b <;> simp [eq_comm]

variable {Q V Z M U : Type} {w : ℕ}
variable [Fintype Q] [Fintype V] [Fintype Z] [Fintype M] [Fintype U]

/-- The security experiment fixes the auxiliary workspace before sampling the matrix and tables.
The matrix can determine the prefix. Only its measured history selects the receiver's bit.
The continuation receives the locally retained tape, first flight, current tables and live
registers. A native implementation must account for its oracle accesses and computation. -/
structure Replay (q N n : ℕ) (Q V Z M U : Type) (w : ℕ) [Fact q.Prime]
    [Fintype Q] [Fintype Z] [Fintype M] [Fintype U] where
  mr : Key q N ↪ BitVec w
  proof : V ↪ BitVec w
  initial : ProofInterface.Workspace (Key q N) Q Z w
  normalized : ‖initial‖ = 1
  before : Setup q N n → MeasuredQueries.Schedule (Key q N ⊕ Q) w Z M
  choose : Setup q N n → M → Option Bool
  after : Setup q N n → Tape q N n → Continuation (Key q N) Q V Z M U w

namespace Replay

/-! A purely measured continuation admits the query-preserving translation below.
General continuations can also include trusted classical proof checks and decryption. -/
noncomputable def ofSchedule (mr : Key q N ↪ BitVec w) (proof : V ↪ BitVec w)
    (initial : ProofInterface.Workspace (Key q N) Q Z w) (normalized : ‖initial‖ = 1)
    (before : Setup q N n → MeasuredQueries.Schedule (Key q N ⊕ Q) w Z M)
    (choose : Setup q N n → M → Option Bool)
    (after : Setup q N n → Tape q N n → M → Flight (Key q N) →
      MeasuredQueries.Schedule (Key q N ⊕ Q) w Z U)
    (accepts : Setup q N n → Tape q N n → M → Flight (Key q N) → U →
      Finset (MeasuredQueries.Basis (Key q N ⊕ Q) w Z)) :
    Replay q N n Q V Z M (U × MeasuredQueries.Basis (Key q N ⊕ Q) w Z) w :=
  ⟨mr, proof, initial, normalized, before, choose,
    fun A tape => Continuation.ofSchedule mr proof (after A tape) (accepts A tape)⟩

variable (E : Replay q N n Q V Z M U w)

@[expose] def pre (A : Setup q N n) : ProofInterface.Prefix (Key q N) Q V Z M w :=
  ⟨E.mr, E.proof, E.before A, E.initial, E.normalized⟩

/-- A single decisional LWE test. The local tape law draws one independent normal key.
The challenger target enters only in the opposite-key write of `programmedWith`. -/
@[expose] noncomputable def reduction (noise : PMF (ZMod q)) (challenge : Challenge q N n) : ℝ :=
  let (A, u) := challenge
  average (tapeLaw noise) fun localTape =>
    programmedWith (E.pre A) (E.choose A) (E.after A localTape) (normalKey A localTape) u

/-- The previous hybrid, with a locally generated normal key and an independent uniform
opposite key. -/
@[expose] noncomputable def oneNormal (noise : PMF (ZMod q)) : ℝ :=
  𝔼 A : Setup q N n, average (tapeLaw noise) fun localTape =>
    programmedAccept (E.pre A) (E.choose A) (E.after A localTape) (normalKey A localTape)

/-- The next hybrid generates both normal keys under the same matrix. The selected
secret continues to drive the honest receiver; the opposite secret is never passed to
the observation or used to control the interaction at this step. -/
@[expose] noncomputable def bothNormal (noise : PMF (ZMod q)) : ℝ :=
  𝔼 A : Setup q N n, average (tapeLaw noise) fun localTape =>
    average (tapeLaw noise) fun oppositeTape =>
      programmedWith (E.pre A) (E.choose A) (E.after A localTape)
        (normalKey A localTape) (normalKey A oppositeTape)

/-- Observe the first flight from one history, given the two tapes and addresses in role order. -/
@[expose] noncomputable def roleBranch (A : Setup q N n)
    (H : ProofInterface.Tables (Key q N) Q V) (m : M)
    (selected opposite : Seed q N n) : ℝ :=
  let b := E.choose A m
  let a := opposite.2
  let t := selected.2
  let G := if b.isSome then
    updated H (normalKey A selected.1) a t (normalKey A opposite.1) else H
  (E.after A selected.1).accept G m (flight b a t) ((E.pre A).branch H m)

/-- The continuation now takes two branch-labelled seeds. The waiting history still emits
no packet and keeps the original table. It uses the label-zero tape for its private state. -/
@[expose] noncomputable def labelledBranch (A : Setup q N n)
    (H : ProofInterface.Tables (Key q N) Q V) (m : M) (seeds : Real.Branches (Seed q N n)) : ℝ :=
  let b := (E.choose A m).getD false
  E.roleBranch A H m (seeds b) (seeds (!b))

omit [Fintype V] in
/-- On an issued choice, the state and packet use the two labelled seeds directly. -/
theorem labelledBranch_issued (A : Setup q N n)
    (H : ProofInterface.Tables (Key q N) Q V) (m : M) (seeds : Real.Branches (Seed q N n))
    {b : Bool} (choice : E.choose A m = some b) :
    E.labelledBranch A H m seeds =
      (E.after A (seeds b).1).accept (labelledUpdate A H seeds) m
        (if (seeds false).2 = (seeds true).2 then .abort b else .sent b (labelledAddresses seeds))
        ((E.pre A).branch H m) := by
  simp only [labelledBranch, roleBranch, choice, Option.getD_some, Option.isSome_some,
    ↓reduceIte, update_labelled, flight_labelled]

private theorem average_seeds (noise : PMF (ZMod q)) (f : Seed q N n → Seed q N n → ℝ) :
    (average (tapeLaw noise) fun s => average (tapeLaw noise) fun o =>
        (𝔼 a : Key q N, 𝔼 t : Key q N, f (s, t) (o, a))) =
      average (seedLaw noise) (fun selected => average (seedLaw noise) (f selected)) := by
  simp only [seedLaw, ← average_uniform, average_bind, average_map]
  apply congrArg (average (tapeLaw noise))
  funext s
  calc
    _ = average (tapeLaw noise) (fun o => average (uniformOfFintype (Key q N)) fun t =>
          average (uniformOfFintype (Key q N)) fun a => f (s, t) (o, a)) := by
      apply congrArg (average (tapeLaw noise))
      funext o
      exact average_comm _ _ _
    _ = _ := average_comm _ _ _

/-- Draw two independent seeds in branch order before using any measured history. -/
@[expose] noncomputable def labelledNormal [DecidableEq Q] [Nonempty V] (noise : PMF (ZMod q)) : ℝ :=
  𝔼 A : Setup q N n, 𝔼 H : ProofInterface.Tables (Key q N) Q V,
    average (seedLaw noise) fun zero => average (seedLaw noise) fun one =>
      ∑ m, E.labelledBranch A H m (label false zero one)

/-- Relabel both tapes and addresses at the live cut while keeping each tape paired with its
own address. This preserves the acceptance of any continuation receiving the live residual. -/
theorem bothNormal_eq_labelled [DecidableEq Q] [Nonempty V] (noise : PMF (ZMod q)) :
    E.bothNormal noise = E.labelledNormal noise := by
  rw [bothNormal, labelledNormal]
  apply Finset.expect_congr rfl
  intro A _
  have step (s o : Tape q N n) :
      programmedWith (E.pre A) (E.choose A) (E.after A s) (normalKey A s) (normalKey A o) =
        𝔼 H : ProofInterface.Tables (Key q N) Q V,
          𝔼 a : Key q N, 𝔼 t : Key q N, ∑ m, E.roleBranch A H m (s, t) (o, a) := by
    simp only [programmedWith, programmedAt, roleBranch]
    congr!
  simp only [step, ← average_uniform]
  simp_rw [average_comm (tapeLaw noise)
    (uniformOfFintype (ProofInterface.Tables (Key q N) Q V))]
  apply congrArg (average (uniformOfFintype (ProofInterface.Tables (Key q N) Q V)))
  funext H
  simp_rw [AdaptiveProof.average_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [average_uniform]
  rw [average_seeds noise (E.roleBranch A H m)]
  calc
    _ = average (seedLaw noise) (fun selected => average (seedLaw noise) fun opposite =>
          E.labelledBranch A H m (label ((E.choose A m).getD false) selected opposite)) := by
      simp only [labelledBranch, label_chosen, label_other]
    _ = _ := average_label_exchange _ _ _

theorem uniform_reduction (noise : PMF (ZMod q)) :
    average uniformChallenge (E.reduction noise) = E.oneNormal noise := by
  rw [uniformChallenge, average_bind, average_uniform, oneNormal]
  apply Finset.expect_congr rfl
  intro A _
  rw [average_map]
  change (average (uniformOfFintype (Key q N)) fun u =>
    average (tapeLaw noise) fun localTape => programmedWith (E.pre A) (E.choose A)
      (E.after A localTape) (normalKey A localTape) u) = _
  rw [average_comm]
  simp only [average_uniform, programmedAccept]

theorem normal_reduction (noise : PMF (ZMod q)) :
    average (normalChallenge noise) (E.reduction noise) = E.bothNormal noise := by
  rw [normalChallenge, average_bind, average_uniform, bothNormal]
  apply Finset.expect_congr rfl
  intro A _
  rw [average_map]
  change (average (tapeLaw noise) fun oppositeTape =>
    average (tapeLaw noise) fun localTape => programmedWith (E.pre A) (E.choose A)
      (E.after A localTape) (normalKey A localTape) (normalKey A oppositeTape)) = _
  exact average_comm _ _ _

theorem endpoint_gap (noise : PMF (ZMod q)) :
    |E.bothNormal noise - E.oneNormal noise| = advantage noise (E.reduction noise) := by
  rw [advantage, uniform_reduction, normal_reduction]

/-- A bounded native implementation of the constructed test transfers one quantum-QROM LWE
loss. The pointwise implementation error can account for bounded-time private samplers and
circuit approximation. Its resource bound uses the complete native test, including its prefix,
local key generation and suffix. -/
theorem endpoint_gap_within (noise : PMF (ZMod q))
    {O : LocalUC.Oracle} {security : ℕ} (encode : Challenge q N n ↪ List Bool)
    (inputLength : ℕ) (budget : OracleCircuit.Resources) {ε η : ℝ}
    (secure : DecisionWithin O security encode noise inputLength budget ε)
    (test : NativeTest O security) (cost : test.within encode inputLength budget)
    (implementation : ∀ c, |E.reduction noise c - test.score encode c| ≤ η) :
    |E.bothNormal noise - E.oneNormal noise| ≤ ε + 2 * η := by
  rw [endpoint_gap, advantage]
  have normal := ProofInterface.average_gap_le (normalChallenge noise) implementation
  have uniform := ProofInterface.average_gap_le uniformChallenge implementation
  have bound := secure test cost
  unfold advantage at bound
  calc
    _ ≤ |average (normalChallenge noise) (E.reduction noise) -
          average (normalChallenge noise) (test.score encode)| +
        |average (normalChallenge noise) (test.score encode) -
          average uniformChallenge (test.score encode)| +
        |average uniformChallenge (E.reduction noise) - average uniformChallenge (test.score encode)| := by
      have x := abs_add_le
        ((average (normalChallenge noise) (E.reduction noise) -
          average (normalChallenge noise) (test.score encode)) +
          (average (normalChallenge noise) (test.score encode) - average uniformChallenge (test.score encode)))
        (-(average uniformChallenge (E.reduction noise) - average uniformChallenge (test.score encode)))
      rw [abs_neg] at x
      have y := abs_add_le
        (average (normalChallenge noise) (E.reduction noise) - average (normalChallenge noise) (test.score encode))
        (average (normalChallenge noise) (test.score encode) - average uniformChallenge (test.score encode))
      have rearrange :
          average (normalChallenge noise) (E.reduction noise) -
              average uniformChallenge (E.reduction noise) =
            ((average (normalChallenge noise) (E.reduction noise) -
              average (normalChallenge noise) (test.score encode)) +
              (average (normalChallenge noise) (test.score encode) -
                average uniformChallenge (test.score encode))) +
              -(average uniformChallenge (E.reduction noise) -
                average uniformChallenge (test.score encode)) := by ring
      rw [rearrange]
      exact x.trans (add_le_add y le_rfl)
    _ ≤ ε + 2 * η := by linarith

end Replay

end Replay

section ImmutableOracle

open SenderProgramming

variable {Q V Z U : Type} {w : ℕ} [Fintype Q] [DecidableEq Q] [Fintype Z] [Fintype U]

/-- Every ordinary entry is forwarded to the read-only challenger oracle. An issued
distinct flight replaces only its two MR19 entries. -/
@[expose] def forwarded (issued : Bool) (a t : Key q N) :
    Key q N ⊕ Q → Option (Key q N ⊕ Q)
  | .inl x => if issued ∧ t ≠ a ∧ (x = a ∨ x = t) then none else some (.inl x)
  | .inr j => some (.inr j)

@[expose] def replacement (mr : Key q N ↪ BitVec w) (p a t u : Key q N) :
    Key q N ⊕ Q → BitVec w
  | .inl x => if x = a then mr (p - t) else if x = t then mr (u - a) else 0
  | .inr _ => 0

omit [Fintype Q] [DecidableEq Q] in
theorem immutable_table_eq (mr : Key q N ↪ BitVec w) (proof : V ↪ BitVec w)
    (H : ProofInterface.Tables (Key q N) Q V) (issued : Bool) (p a t u : Key q N) :
    DomainQuery.table (forwarded issued a t) (replacement mr p a t u) (H.encode mr proof) =
      (if issued then updated H p a t u else H).encode mr proof := by
  funext d
  cases issued with
  | false => cases d <;> rfl
  | true =>
    cases d with
    | inr j => simp [DomainQuery.table, forwarded, ProofInterface.Tables.encode]
    | inl x =>
      by_cases same : t = a
      · simp [DomainQuery.table, forwarded, updated, same]
      · by_cases ha : x = a
        · subst x
          simp [DomainQuery.table, forwarded, replacement, ProofInterface.Tables.encode, same]
        · by_cases ht : x = t
          · subst x
            simp [DomainQuery.table, forwarded, replacement, ProofInterface.Tables.encode, same]
          · simp [DomainQuery.table, forwarded, ProofInterface.Tables.encode, same, ha, ht,
              updated_other]

/-- The caller's suffix can read the programmed table using the original QROM gate. Each
suffix slot makes one real challenger query, even in a superposition of programmed and
unprogrammed addresses. The inert scratch is fixed independently of the challenge. -/
theorem immutable_suffix (mr : Key q N ↪ BitVec w) (proof : V ↪ BitVec w)
    (H : ProofInterface.Tables (Key q N) Q V) (issued : Bool) (p a t u : Key q N)
    (suffix : MeasuredQueries.Schedule (Key q N ⊕ Q) w Z U)
    (ψ : ProofInterface.Workspace (Key q N) Q Z w) (outcome : U) :
    let dummy := Sum.inl (0 : Key q N)
    let pass := forwarded (Q := Q) issued a t
    let newValue := replacement (Q := Q) mr p a t u
    let lowered := DomainQuery.lower dummy pass newValue suffix
    MeasuredQueries.queries lowered = MeasuredQueries.queries suffix ∧
      MeasuredQueries.branch (H.encode mr proof) (DomainQuery.attach dummy (DomainQuery.scale w) ψ)
        lowered outcome = DomainQuery.attach dummy (DomainQuery.scale w)
          (MeasuredQueries.branch ((if issued then updated H p a t u else H).encode mr proof)
            ψ suffix outcome) := by
  dsimp only
  constructor
  · exact DomainQuery.queries_lower _ _ _ _
  · rw [DomainQuery.branch_lower, immutable_table_eq]

end ImmutableOracle

end EchoOT.SenderLWE
