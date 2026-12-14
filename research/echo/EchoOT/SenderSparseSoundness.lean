module

public import EchoOT.SenderLWE
public import EchoOT.SenderSoundPrefix
import all EchoOT.DomainQuery

/-!
# Sparse MR19 overrides in the corrupt-sender soundness test

The observer is given the original read-only joint oracle. It forwards every proof
address and every ordinary MR19 address. After the measured choice, two known
replacement values suffice to interpret all later queries. The prover submits its
packet after that prefix, and soundness is evaluated against the same proof table.
-/

public section

namespace EchoOT.SenderSparseSoundness

open Cslib.Quantum Cslib.Probability.PMF Finset
open ReceiverPrefix (Key)
open SenderSoundness (Address Workspace Frame Receipt FlightReplay Trial)
open SenderSoundPrefix (ScheduleFamily Grafted FixedFlight)
open SenderLWE (forwarded replacement)
open scoped BigOperators Classical

variable {q N w : ℕ} [Fact q.Prime] {Q V Z M : Type}
variable [Fintype Q] [DecidableEq Q] [Fintype Z] [Fintype M]

/-- The four finite values kept by the observer. The original table is never a field. -/
structure Parameters (K : Type) where
  key₀ : K
  address₁ : K
  address₀ : K
  key₁ : K

@[expose] def Parameters.withOriginal {K : Type} (D : Parameters K) (H : K → K) : FixedFlight K :=
  ⟨H, D.key₀, D.address₁, D.address₀, D.key₁⟩

abbrev Logical (q N : ℕ) (Q Z : Type) (w : ℕ) :=
  DomainQuery.Logical (Address (Key q N) Q) Z w

abbrev Physical (q N : ℕ) (Q Z : Type) (w : ℕ) [Fact q.Prime] [Fintype Q] [Fintype Z] :=
  Workspace (Key q N) Q (Logical q N Q Z w) w

abbrev dummy : Address (Key q N) Q := .inl 0

structure Compiled (q N : ℕ) (Q Z M T : Type) (w : ℕ)
    [Fact q.Prime] [Fintype Q] [Fintype Z] where
  History : Type
  finite : Fintype History
  labels : History ≃ M × T
  schedule : letI := finite
    MeasuredQueries.Schedule (Address (Key q N) Q) w (Logical q N Q Z w) History

attribute [instance] Compiled.finite

variable (D : Parameters (Key q N)) (choose : M → Option Bool)
  (mrCode : Key q N ↪ BitVec w)

/-- Extend an already lowered prefix with the actual common-shape receipt schedules.
Only the observed first-flight history decides whether a later slot uses an override. -/
@[expose] noncomputable def extend
    (before : MeasuredQueries.Schedule (Address (Key q N) Q) w (Logical q N Q Z w) M)
    {T : Type} [Fintype T] : ScheduleFamily (Key q N) Q Z M w T → Compiled q N Q Z M T w
  | .start =>
    ⟨M, inferInstance, ⟨fun m => (m, ()), Prod.fst, fun _ => rfl, fun ⟨_, ()⟩ => rfl⟩, before⟩
  | .localStep (history := _) (outputs := _) p emit =>
    let G := extend before p
    ⟨G.History × _, inferInstance, Grafted.addLabel G.labels,
      .localStep G.schedule fun h => DomainQuery.liftEmit (emit (G.labels h).1 (G.labels h).2)⟩
  | .slot (history := _) (outputs := _) p prepare emit =>
    let G := extend before p
    let pass := fun h => forwarded (Q := Q) (choose (G.labels h).1).isSome D.address₁ D.address₀
    let value := replacement (Q := Q) mrCode D.key₀ D.address₁ D.address₀ D.key₁
    ⟨G.History × _, inferInstance, Grafted.addLabel G.labels,
      .slot G.schedule
        (fun h => (DomainQuery.route dummy (pass h)).comp
          (DomainQuery.liftOp (prepare (G.labels h).1 (G.labels h).2)))
        (fun h => (DomainQuery.liftEmit (emit (G.labels h).1 (G.labels h).2)).comp
          (DomainQuery.finish dummy (pass h) value))⟩

theorem extend_queries
    (before : MeasuredQueries.Schedule (Address (Key q N) Q) w (Logical q N Q Z w) M)
    {T : Type} [Fintype T] (suffix : ScheduleFamily (Key q N) Q Z M w T) :
    MeasuredQueries.queries (extend D choose mrCode before suffix).schedule =
      MeasuredQueries.queries before + suffix.queries := by
  induction suffix with
  | start => exact (Nat.add_zero _).symm
  | localStep p emit ih => exact ih
  | slot p prepare emit ih =>
    change MeasuredQueries.queries (extend D choose mrCode before p).schedule + 1 =
      MeasuredQueries.queries before + (p.queries + 1)
    rw [ih, Nat.add_assoc]

theorem extend_branch (proofCode : V ↪ BitVec w) (H : ProofInterface.Tables (Key q N) Q V)
    (before : MeasuredQueries.Schedule (Address (Key q N) Q) w (Logical q N Q Z w) M)
    (initial : Physical q N Q Z w) (residual : M → Workspace (Key q N) Q Z w)
    (c : ℂ) (prefixAgreement : ∀ m, MeasuredQueries.branch (H.encode mrCode proofCode) initial before m =
      DomainQuery.attach dummy c (residual m))
    {T : Type} [Fintype T] (suffix : ScheduleFamily (Key q N) Q Z M w T)
    (h : (extend D choose mrCode before suffix).History) :
    let G := extend D choose mrCode before suffix
    let m := (G.labels h).1
    let t := (G.labels h).2
    let current := ((D.withOriginal H.1).current (choose m), H.2)
    MeasuredQueries.branch (H.encode mrCode proofCode) initial G.schedule h =
      DomainQuery.attach dummy c
        (MeasuredQueries.branch (ProofInterface.Tables.encode current mrCode proofCode)
          (residual m) (suffix.forHistory m) t) := by
  induction suffix with
  | start => exact prefixAgreement h
  | @localStep T U _ _ p emit ih =>
    change (extend D choose mrCode before p).History × U at h
    obtain ⟨h,o⟩ := h
    let G := extend D choose mrCode before p
    let m := (G.labels h).1
    let t := (G.labels h).2
    let F := ProofInterface.Tables.encode ((D.withOriginal H.1).current (choose m), H.2) mrCode proofCode
    change ClassicalPort.residual o (DomainQuery.liftEmit (emit m t)
      (MeasuredQueries.branch (H.encode mrCode proofCode) initial G.schedule h)) =
      DomainQuery.attach dummy c (ClassicalPort.residual o
        (emit m t (MeasuredQueries.branch F (residual m) (p.forHistory m) t)))
    rw [ih h, DomainQuery.emit_attach]
  | @slot T U _ _ p prepare emit ih =>
    change (extend D choose mrCode before p).History × U at h
    obtain ⟨h,o⟩ := h
    let G := extend D choose mrCode before p
    let m := (G.labels h).1
    let t := (G.labels h).2
    let F := ProofInterface.Tables.encode ((D.withOriginal H.1).current (choose m), H.2) mrCode proofCode
    let pass := forwarded (Q := Q) (choose m).isSome D.address₁ D.address₀
    let value := replacement (Q := Q) mrCode D.key₀ D.address₁ D.address₀ D.key₁
    change ClassicalPort.residual o (DomainQuery.liftEmit (emit m t)
      (DomainQuery.finish dummy pass value (Hybrid.queryGate (H.encode mrCode proofCode)
        (DomainQuery.route dummy pass (DomainQuery.liftOp (prepare m t)
          (MeasuredQueries.branch (H.encode mrCode proofCode) initial G.schedule h)))))) =
      DomainQuery.attach dummy c (ClassicalPort.residual o (emit m t
        (Hybrid.queryGate F (prepare m t (MeasuredQueries.branch F (residual m) (p.forHistory m) t)))))
    rw [ih h, DomainQuery.lift_attach, DomainQuery.signal, DomainQuery.emit_attach]
    unfold pass value
    rw [SenderLWE.immutable_table_eq]
    have current := FixedFlight.current_eq (D.withOriginal H.1) (choose m) H.2
    have table := congrArg (fun F => ProofInterface.Tables.encode F mrCode proofCode) current
    change F = (if (choose m).isSome then
      SenderProgramming.updated H D.key₀ D.address₁ D.address₀ D.key₁ else H).encode mrCode proofCode at table
    rw [← table]

variable (pre : ProofInterface.Prefix (Key q N) Q V Z M w)

@[expose] noncomputable def observe {T : Type} [Fintype T]
    (suffix : ScheduleFamily (Key q N) Q Z M w T) : Compiled q N Q Z M T w :=
  extend D choose pre.mr
    (DomainQuery.lower dummy (forwarded false D.address₁ D.address₀)
      (replacement pre.mr D.key₀ D.address₁ D.address₀ D.key₁) pre.schedule) suffix

theorem observe_queries {T : Type} [Fintype T] (suffix : ScheduleFamily (Key q N) Q Z M w T) :
    MeasuredQueries.queries (observe D choose pre suffix).schedule =
      MeasuredQueries.queries pre.schedule + suffix.queries := by
  unfold observe
  rw [extend_queries, DomainQuery.queries_lower]

theorem observe_branch {T : Type} [Fintype T] (suffix : ScheduleFamily (Key q N) Q Z M w T)
    (H : ProofInterface.Tables (Key q N) Q V) (h : (observe D choose pre suffix).History) :
    let G := observe D choose pre suffix
    let m := (G.labels h).1
    let t := (G.labels h).2
    let current := ((D.withOriginal H.1).current (choose m), H.2)
    MeasuredQueries.branch (H.encode pre.mr pre.proof)
        (DomainQuery.attach dummy (DomainQuery.scale w) pre.state) G.schedule h =
      DomainQuery.attach dummy (DomainQuery.scale w)
        (MeasuredQueries.branch (ProofInterface.Tables.encode current pre.mr pre.proof)
          (pre.branch H m) (suffix.forHistory m) t) := by
  unfold observe
  apply extend_branch
  intro m
  simpa only [ProofInterface.Prefix.branch, Bool.false_eq_true, ↓reduceIte] using
    (SenderLWE.immutable_suffix pre.mr pre.proof H false D.key₀ D.address₁ D.address₀ D.key₁
      pre.schedule pre.state m).2

section Soundness

variable {P : Real.Primitives (Key q N)} {T L SC : Type} [Fintype T] [Fintype L]
variable (source : FlightReplay P Q Z M T L w) (secrets : Bool → Real.Branches P.Secret)
variable (suffix : ScheduleFamily (Key q N) Q Z M w T)

/-- Decode the delivered packet using the two keys this observer prescribed. -/
@[expose] def submit (receive : M → T → Receipt P) (m : M) (t : T) :
    Option (ProofInterface.Statement P × P.Proof) :=
  match choose m, receive m t with
  | some _, .delivered ct π =>
    if D.address₀ ≠ D.address₁ then
      some ((SenderProgramming.orient false D.address₁ D.address₀,
        fun b => if b then D.key₁ else D.key₀, ct), π)
    else none
  | _, _ => none

omit [DecidableEq Q] [Fintype M] in
theorem submit_eq (H : Key q N → Key q N) (m : M) (t : T) :
    submit D choose source.receive m t =
      (SenderSoundPrefix.frameFor (D.withOriginal H) source secrets (choose m) m t).submit := by
  cases chosen : choose m with
  | none => simp [submit, chosen, SenderSoundPrefix.frameFor, Frame.submit]
  | some b =>
    by_cases distinct : D.address₀ ≠ D.address₁
    · cases received : source.receive m t with
      | withheld | abort =>
        simp [submit, chosen, received, SenderSoundPrefix.frameFor, Parameters.withOriginal, distinct,
          Receipt.frame, Frame.submit]
      | delivered ct π =>
        have keys : ∀ j, (SenderProgramming.orient false D.address₁ D.address₀) j +
            (D.withOriginal H).current (some b)
              ((SenderProgramming.orient false D.address₁ D.address₀) (!j)) =
                if j then D.key₁ else D.key₀ :=
          fun j => (D.withOriginal H).current_key b j distinct
        simp [submit, chosen, SenderSoundPrefix.frameFor, Parameters.withOriginal, distinct,
          Receipt.frame, Frame.submit, SenderSoundness.Keys.statement, received]
        exact (funext keys).symm
    · cases received : source.receive m t <;>
        simp [submit, chosen, SenderSoundPrefix.frameFor, Parameters.withOriginal, distinct, received, Frame.submit]

/-- One observer for the joint random oracle. The schedule and submission
contain no parameters for the original MR19 table or for the proof table. -/
@[expose] noncomputable def soundnessTest : ProofInterface.SoundnessTest (Key q N) Q V
    (ProofInterface.Statement P) P.Proof (Logical q N Q Z w) (observe D choose pre suffix).History w :=
  let G := observe D choose pre suffix
  { pre := {
      mr := pre.mr
      proof := pre.proof
      schedule := G.schedule
      state := DomainQuery.attach dummy (DomainQuery.scale w) pre.state
      normalized := (DomainQuery.norm_attach _ _).trans pre.normalized }
    submit := fun h => submit D choose source.receive (G.labels h).1 (G.labels h).2 }

theorem soundnessTest_queries :
    MeasuredQueries.queries (soundnessTest D choose pre source suffix).pre.schedule =
      MeasuredQueries.queries pre.schedule + suffix.queries :=
  observe_queries D choose pre suffix

variable [Fintype V]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
  P.Proof P.ProofCoins SC)

/-- The measured bad mass, averaged over the live joint oracle, is precisely
the error of the single sparse observer. -/
theorem soundnessError_eq :
    ProofInterface.Experiment.soundnessError (valid := ProofInterface.relation P) S
      (soundnessTest D choose pre source suffix).pre (soundnessTest D choose pre source suffix).submit =
      𝔼 H : ProofInterface.Tables (Key q N) Q V,
        (SenderSoundPrefix.trial (D.withOriginal H.1) choose source secrets pre suffix).badAtTable S H.2 := by
  classical
  unfold ProofInterface.Experiment.soundnessError ProofInterface.Experiment.score
  apply expect_congr rfl
  intro H _
  unfold Trial.badAtTable
  let G := observe D choose pre suffix
  let D' := D.withOriginal H.1
  let J := SenderSoundPrefix.observation D' choose pre suffix
  let E := G.labels.trans J.labels.symm
  apply Fintype.sum_equiv E _ _
  intro h
  let m := (G.labels h).1
  let t := (G.labels h).2
  have label : J.labels (E h) = G.labels h := J.labels.apply_symm_apply _
  let X := SenderSoundPrefix.trial D' choose source secrets pre suffix
  have obs := observe_branch D choose pre suffix H h
  have ref := SenderSoundPrefix.trial_branch D' choose source secrets pre suffix H.2 (E h)
  have norm : ‖(soundnessTest D choose pre source suffix).pre.branch H h‖ =
      ‖X.before.branch X.mrCode X.proofCode H.2 X.state (E h)‖ := by
    change MeasuredQueries.branch (H.encode pre.mr pre.proof)
      (DomainQuery.attach dummy (DomainQuery.scale w) pre.state) G.schedule h = _ at obs
    dsimp only [soundnessTest, ProofInterface.Prefix.branch]
    rw [obs, DomainQuery.norm_attach]
    change X.before.branch X.mrCode X.proofCode H.2 X.state (E h) =
      MeasuredQueries.branch
        (ProofInterface.Tables.encode (D'.current (choose (J.labels (E h)).1), H.2) pre.mr pre.proof)
          (pre.branch (D'.original,H.2) (J.labels (E h)).1)
          (suffix.forHistory (J.labels (E h)).1) (J.labels (E h)).2 at ref
    rw [ref, label]
    rfl
  have pkt : (soundnessTest D choose pre source suffix).submit h = (X.frame (E h)).submit := by
    change submit D choose source.receive m t =
      (SenderSoundPrefix.frameFor D' source secrets (choose (J.labels (E h)).1)
        (J.labels (E h)).1 (J.labels (E h)).2).submit
    rw [label]
    exact submit_eq D choose source secrets H.1 m t
  change _ = (if SenderSoundness.falseAccept S H.2 (X.frame (E h)) then
      ‖X.before.branch X.mrCode X.proofCode H.2 X.state (E h)‖ ^ 2 else 0)
  dsimp only
  rw [pkt, norm]
  cases X.frame (E h) with
  | withheld | abort => simp [Frame.submit, SenderSoundness.falseAccept]
  | confirmation ctx ct π =>
    by_cases bad : ((S.verify (ctx.statement ct) π).run H.2).1 = true ∧
        ¬ ProofInterface.language (ProofInterface.relation P) (ctx.statement ct) <;>
      simp [Frame.submit, SenderSoundness.falseAccept, SenderSoundness.verify, bad]

variable [Fintype P.ProofCoins] [Fintype SC]

theorem bad_le
    (tests : ProofInterface.Admissible (Key q N) Q V (ProofInterface.Statement P)
      (ProofInterface.Witness P) P.Proof w (ProofInterface.relation P))
    {εcmp εsnd εzk : ℝ} (secure : ProofInterface.Satisfies (ProofInterface.relation P) S tests εcmp εsnd εzk)
    (admitted : tests.soundness (soundnessTest D choose pre source suffix)) :
    (𝔼 H : ProofInterface.Tables (Key q N) Q V,
      (SenderSoundPrefix.trial (D.withOriginal H.1) choose source secrets pre suffix).badAtTable S H.2)
        ≤ εsnd := by
  rw [← soundnessError_eq D choose pre source secrets suffix S]
  exact secure.soundness _ admitted

/-- Soundness admission for the concrete query-count test class. The local
operations in the measured schedule are left unrestricted by this class. -/
theorem bad_le_queryBudgets (qCmp qSnd qZk : ℕ)
    {εcmp εsnd εzk : ℝ} (secure : ProofInterface.Satisfies (ProofInterface.relation P) S
      (ProofInterface.Admissible.queryBudgets (K := Key q N) (A := Q) (V := V)
        (Proof := P.Proof) (width := w) (ProofInterface.relation P) qCmp qSnd qZk) εcmp εsnd εzk)
    (cap : MeasuredQueries.queries pre.schedule + suffix.queries ≤ qSnd) :
    (𝔼 H : ProofInterface.Tables (Key q N) Q V,
      (SenderSoundPrefix.trial (D.withOriginal H.1) choose source secrets pre suffix).badAtTable S H.2)
        ≤ εsnd := by
  apply bad_le D choose pre source secrets suffix S _ secure
  change MeasuredQueries.queries (soundnessTest D choose pre source suffix).pre.schedule ≤ qSnd
  rw [soundnessTest_queries]
  exact cap

end Soundness

end EchoOT.SenderSparseSoundness
