module

public import EchoOT.SenderSoundness

/-!
# Extending the measured first flight to the delivered confirmation

The receipt schedules can have different gates and measurements for different
first-flight histories. A common shape fixes their intermediate outcome types
and query slots. Grafting them onto the actual prefix keeps the original
quantum branch and chooses the current MR19 table from the recorded history.
-/

public section

namespace EchoOT.SenderSoundPrefix

open Cslib.Quantum Finset
open scoped BigOperators Classical

variable {K Q V Z M : Type} {w : Nat}
variable [Fintype K] [Fintype Q] [Fintype Z] [Fintype M]

/-- Dependence on the first-flight history enters the actual preparations
and classical emissions. Each history still has the same manifest shape. -/
inductive ScheduleFamily (K Q Z M : Type) (w : Nat) [Fintype K] [Fintype Q] [Fintype Z] :
    (T : Type) → [Fintype T] → Type 1
  | start : ScheduleFamily K Q Z M w Unit
  | localStep {T U : Type} [history : Fintype T] [outputs : Fintype U]
      (prior : ScheduleFamily K Q Z M w T)
      (emit : M → Interaction.Activation U T (MeasuredQueries.Basis (K ⊕ Q) w Z)) :
      ScheduleFamily K Q Z M w (T × U)
  | slot {T U : Type} [history : Fintype T] [outputs : Fintype U]
      (prior : ScheduleFamily K Q Z M w T)
      (prepare : M → T → SenderSoundness.Workspace K Q Z w →ₗᵢ[ℂ] SenderSoundness.Workspace K Q Z w)
      (emit : M → Interaction.Activation U T (MeasuredQueries.Basis (K ⊕ Q) w Z)) :
      ScheduleFamily K Q Z M w (T × U)

namespace ScheduleFamily

@[expose] def queries {T : Type} [Fintype T] : ScheduleFamily K Q Z M w T → ℕ
  | .start => 0
  | .localStep (history := _) (outputs := _) p _ => queries p
  | .slot (history := _) (outputs := _) p _ _ => queries p + 1

@[expose] def forHistory {T : Type} [Fintype T] (m : M) :
    ScheduleFamily K Q Z M w T → MeasuredQueries.Schedule (K ⊕ Q) w Z T
  | .start => .start
  | .localStep (history := _) (outputs := _) p emit => .localStep (forHistory m p) (emit m)
  | .slot (history := _) (outputs := _) p prepare emit => .slot (forHistory m p) (prepare m) (emit m)

omit [Fintype M] in
theorem forHistory_queries {T : Type} [Fintype T] (p : ScheduleFamily K Q Z M w T) (m : M) :
    MeasuredQueries.queries (p.forHistory m) = p.queries := by
  induction p <;> simp_all [forHistory, queries, MeasuredQueries.queries]

end ScheduleFamily

/-- Use a fixed MR19 table up to the measured first-flight boundary. The
proof component is left as the input to the soundness observer. -/
@[expose] def fixedBefore (H : K → K) {T : Type} [Fintype T] :
    MeasuredQueries.Schedule (K ⊕ Q) w Z T → SenderSoundness.Prefix K Q Z w T
  | .start => .start
  | .localStep (history := _) (outcomes := _) p emit => .localStep (fixedBefore H p) emit
  | .slot (history := _) (outcomes := _) p prepare emit => .slot (fixedBefore H p) (fun _ => H) prepare emit

omit [Fintype M] in
theorem fixedBefore_queries (H : K → K) {T : Type} [Fintype T]
    (p : MeasuredQueries.Schedule (K ⊕ Q) w Z T) :
    (fixedBefore H p).queries = MeasuredQueries.queries p := by
  induction p <;> simp_all [fixedBefore, SenderSoundness.Prefix.queries, MeasuredQueries.queries]

omit [Fintype M] in
theorem fixedBefore_branch (H : K → K) {T : Type} [Fintype T]
    (p : MeasuredQueries.Schedule (K ⊕ Q) w Z T) (mr : K ↪ BitVec w) (proof : V ↪ BitVec w)
    (F : Q → V) (ψ : SenderSoundness.Workspace K Q Z w) (t : T) :
    (fixedBefore H p).branch mr proof F ψ t =
      MeasuredQueries.branch (ProofInterface.Tables.encode (H,F) mr proof) ψ p t := by
  induction p with
  | start => cases t; rfl
  | localStep p emit ih => obtain ⟨t,o⟩ := t; simp only [fixedBefore, SenderSoundness.Prefix.branch, MeasuredQueries.branch, ih]
  | slot p prepare emit ih => obtain ⟨t,o⟩ := t; simp only [fixedBefore, SenderSoundness.Prefix.branch, MeasuredQueries.branch, ih]

/-- The internal history type follows the existing nested-product schedule
syntax. The equivalence retains both original observed labels. -/
structure Grafted (K Q Z M T : Type) (w : Nat) [Fintype K] [Fintype Q] [Fintype Z] where
  History : Type
  finite : Fintype History
  labels : History ≃ M × T
  before : letI := finite; SenderSoundness.Prefix K Q Z w History

namespace Grafted

attribute [instance] finite

@[expose] def addLabel {R T U : Type} (e : R ≃ M × T) : (R × U) ≃ M × (T × U) :=
  (e.prodCongr (Equiv.refl U)).trans (Equiv.prodAssoc M T U)

@[expose] noncomputable def graft (before : SenderSoundness.Prefix K Q Z w M) (current : M → K → K) :
    ∀ {T : Type} [Fintype T], ScheduleFamily K Q Z M w T → Grafted K Q Z M T w := by
  intro T finite p
  induction p with
  | start =>
    exact
      { History := M
        finite := inferInstance
        labels := ⟨fun m => (m,()), Prod.fst, fun _ => rfl, fun ⟨_,()⟩ => rfl⟩
        before := before }
  | @localStep _ U _ outputs _ emit G =>
    letI := G.finite
    letI := outputs
    exact
      { History := G.History × U
        finite := inferInstance
        labels := addLabel G.labels
        before := .localStep G.before (fun h => emit (G.labels h).1 (G.labels h).2) }
  | @slot _ U _ outputs _ prepare emit G =>
    letI := G.finite
    letI := outputs
    exact
      { History := G.History × U
        finite := inferInstance
        labels := addLabel G.labels
        before := .slot G.before (fun h => current (G.labels h).1)
          (fun h => prepare (G.labels h).1 (G.labels h).2)
          (fun h => emit (G.labels h).1 (G.labels h).2) }

theorem graft_queries (before : SenderSoundness.Prefix K Q Z w M) (current : M → K → K)
    {T : Type} [Fintype T] (p : ScheduleFamily K Q Z M w T) :
    (graft before current p).before.queries = before.queries + p.queries := by
  induction p with
  | start =>
    change before.queries = before.queries + 0
    exact (Nat.add_zero _).symm
  | localStep p emit ih => exact ih
  | slot p prep emit ih =>
    change (graft before current p).before.queries + 1 = before.queries + (p.queries + 1)
    rw [ih, Nat.add_assoc]

theorem graft_branch (before : SenderSoundness.Prefix K Q Z w M) (current : M → K → K)
    {T : Type} [Fintype T] (p : ScheduleFamily K Q Z M w T)
    (mr : K ↪ BitVec w) (proof : V ↪ BitVec w) (F : Q → V)
    (ψ : SenderSoundness.Workspace K Q Z w) (h : (graft before current p).History) :
    let G := graft before current p
    let m := (G.labels h).1
    let t := (G.labels h).2
    G.before.branch mr proof F ψ h =
      MeasuredQueries.branch (ProofInterface.Tables.encode (current m,F) mr proof)
        (before.branch mr proof F ψ m) (p.forHistory m) t := by
  induction p with
  | start => rfl
  | @localStep T U _ _ p emit ih =>
    change (graft before current p).History × U at h
    obtain ⟨h,o⟩ := h
    let G := graft before current p
    let m := (G.labels h).1
    let t := (G.labels h).2
    change ClassicalPort.residual o (emit m t (G.before.branch mr proof F ψ h)) =
      ClassicalPort.residual o (emit m t
        (MeasuredQueries.branch (ProofInterface.Tables.encode (current m,F) mr proof)
          (before.branch mr proof F ψ m) (p.forHistory m) t))
    exact congrArg (fun s => ClassicalPort.residual o (emit m t s)) (ih h)
  | @slot T U _ _ p prepare emit ih =>
    change (graft before current p).History × U at h
    obtain ⟨h,o⟩ := h
    let G := graft before current p
    let m := (G.labels h).1
    let t := (G.labels h).2
    let H := ProofInterface.Tables.encode (current m,F) mr proof
    change ClassicalPort.residual o
        (emit m t (Hybrid.queryGate H (prepare m t (G.before.branch mr proof F ψ h)))) =
      ClassicalPort.residual o (emit m t (Hybrid.queryGate H (prepare m t
        (MeasuredQueries.branch H (before.branch mr proof F ψ m) (p.forHistory m) t))))
    exact congrArg (fun s => ClassicalPort.residual o (emit m t (Hybrid.queryGate H (prepare m t s)))) (ih h)

end Grafted

section Flight

open SenderSoundness

variable [AddCommGroup K] [DecidableEq K]

/-- Fix the original MR19 table and the two independently labelled keys and
addresses. The `chosen` fields have label zero and the `opposite` fields
have label one, independently of the later environment choice. -/
structure FixedFlight (K : Type) where
  original : K → K
  chosenKey : K
  oppositeAddress : K
  chosenAddress : K
  oppositeKey : K

@[expose] def FixedFlight.launch (D : FixedFlight K) (choice : Option Bool) : SenderProgramming.Flight K :=
  match choice with
  | none => .waiting
  | some b => if D.chosenAddress = D.oppositeAddress then .abort b else
    .sent b (SenderProgramming.orient false D.oppositeAddress D.chosenAddress)

@[expose] def FixedFlight.current (D : FixedFlight K) (choice : Option Bool) : K → K :=
  if choice.isSome ∧ D.chosenAddress ≠ D.oppositeAddress then
    Function.update (Function.update D.original D.chosenAddress (D.oppositeKey - D.oppositeAddress))
      D.oppositeAddress (D.chosenKey - D.chosenAddress)
  else D.original

omit [Fintype K] [Fintype Q] in
theorem FixedFlight.current_eq (D : FixedFlight K) (choice : Option Bool) (F : Q → V) :
    (D.current choice,F) =
      if choice.isSome then SenderProgramming.updated (D.original,F) D.chosenKey D.oppositeAddress
        D.chosenAddress D.oppositeKey else (D.original,F) := by
  cases choice <;> by_cases eq : D.chosenAddress = D.oppositeAddress <;>
    simp [FixedFlight.current, SenderProgramming.updated, eq]

omit [Fintype K] [AddCommGroup K] [DecidableEq K] in
theorem orient_distinct {a t : K} (distinct : t ≠ a) (b : Bool) :
    SenderProgramming.orient b a t false ≠ SenderProgramming.orient b a t true := by
  cases b <;> simp [SenderProgramming.orient, distinct, Ne.symm distinct]

omit [Fintype K] in
theorem FixedFlight.current_key (D : FixedFlight K) (b j : Bool)
    (distinct : D.chosenAddress ≠ D.oppositeAddress) :
    let addresses := SenderProgramming.orient false D.oppositeAddress D.chosenAddress
    addresses j + D.current (some b) (addresses (!j)) =
      if j then D.oppositeKey else D.chosenKey := by
  cases j <;> simp [FixedFlight.current, SenderProgramming.orient, distinct]

variable {P : Real.Primitives K} {T L SC : Type} [Fintype T] [Fintype L]
variable (D : FixedFlight K) (choose : M → Option Bool)
variable (source : FlightReplay P Q Z M T L w) (secrets : Bool → Real.Branches P.Secret)

omit [Fintype K] in
theorem FixedFlight.normal_of_keys (choice : Option Bool)
    (normalKeys : ∀ b j, choice = some b →
      ∃ e, (if j then D.oppositeKey else D.chosenKey) = P.normalKey (secrets b j) e) :
    FlightReplay.Normal secrets (D.current choice) (D.launch choice) := by
  cases choice with
  | none => trivial
  | some b =>
    by_cases distinct : D.chosenAddress ≠ D.oppositeAddress
    · simp only [FixedFlight.launch, distinct, ↓reduceIte, FlightReplay.Normal]
      intro _ j
      rw [D.current_key b j distinct]
      exact normalKeys b j rfl
    · simp [FixedFlight.launch, of_not_not distinct, FlightReplay.Normal]

@[expose] def frameFor (choice : Option Bool) (m : M) (t : T) : Frame P (D.current choice) :=
  match choice with
  | none => .withheld
  | some b =>
    if distinct : D.chosenAddress ≠ D.oppositeAddress then
      (source.receive m t).frame ⟨SenderProgramming.orient false D.oppositeAddress D.chosenAddress,
        b, secrets b, orient_distinct distinct false⟩
    else .abort

omit [Fintype M] in
theorem frameFor_normal (choice : Option Bool) (m : M) (t : T)
    (norm : FlightReplay.Normal secrets (D.current choice) (D.launch choice)) :
    (frameFor D source secrets choice m t).dualNormal := by
  cases choice with
  | none => simp [frameFor, Frame.dualNormal]
  | some b =>
    by_cases different : D.chosenAddress ≠ D.oppositeAddress
    · have normal : ∀ j, ∃ e, SenderProgramming.orient false D.oppositeAddress D.chosenAddress j +
          D.current (some b) (SenderProgramming.orient false D.oppositeAddress D.chosenAddress (!j)) =
          P.normalKey (secrets b j) e := by
        simpa [FixedFlight.launch, different, FlightReplay.Normal,
          orient_distinct different false] using norm
      simp only [frameFor]
      rw [dite_eq_left different]
      cases source.receive m t with
      | withheld => trivial
      | abort => trivial
      | delivered c π => exact normal
    · simp [frameFor, different, Frame.dualNormal]

variable (pre : ProofInterface.Prefix K Q V Z M w) (suffix : ScheduleFamily K Q Z M w T)

@[expose] noncomputable def observation : Grafted K Q Z M T w :=
  Grafted.graft (fixedBefore D.original pre.schedule) (fun m => D.current (choose m)) suffix

/-- All receipt labels are included in one observer. Its frame is the
public receipt, with trusted decoder metadata attached at successful first
flights. The slots used on nonissuing histories do not submit a proof. -/
@[expose] noncomputable def trial :
    Trial P Q V Z (observation D choose pre suffix).History L w :=
  let G := observation D choose pre suffix
  { mrCode := pre.mr
    proofCode := pre.proof
    before := G.before
    state := pre.state
    unit := pre.normalized
    mr := fun h => D.current (choose (G.labels h).1)
    frame := fun h => frameFor D source secrets (choose (G.labels h).1) (G.labels h).1 (G.labels h).2
    replay := {
      noEcho := fun h x =>
        let (m,t) := G.labels h
        match D.launch (choose m) with
        | .waiting => source.noFirst m .withheld
        | .abort _ => source.noFirst m .abort
        | .sent _ _ => (source.replay m).noEcho t x
      afterEcho := fun h echo => (source.replay (G.labels h).1).afterEcho (G.labels h).2 echo
      last := fun h l => (source.replay (G.labels h).1).last (G.labels h).2 l
      terminal := fun h l out => (source.replay (G.labels h).1).terminal (G.labels h).2 l out } }

theorem trial_queries : (trial D choose source secrets pre suffix).before.queries =
    MeasuredQueries.queries pre.schedule + suffix.queries := by
  unfold trial observation
  rw [Grafted.graft_queries, fixedBefore_queries]

theorem trial_normal
    (law : ∀ m, FlightReplay.Normal secrets (D.current (choose m)) (D.launch (choose m)))
    (h : (observation D choose pre suffix).History) : ((trial D choose source secrets pre suffix).frame h).dualNormal :=
  frameFor_normal D source secrets _ _ _ (law _)

theorem trial_branch (proofTable : Q → V) (h : (observation D choose pre suffix).History) :
    let G := observation D choose pre suffix
    let (m,t) := G.labels h
    (trial D choose source secrets pre suffix).before.branch pre.mr pre.proof proofTable pre.state h =
      MeasuredQueries.branch (ProofInterface.Tables.encode (D.current (choose m),proofTable) pre.mr pre.proof)
        (pre.branch (D.original,proofTable) m) (suffix.forHistory m) t := by
  have eq := Grafted.graft_branch (fixedBefore D.original pre.schedule)
    (fun m => D.current (choose m)) suffix pre.mr pre.proof proofTable pre.state h
  simp only [fixedBefore_branch] at eq
  exact eq

variable [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
  P.Proof P.ProofCoins SC)

/-- The one observer's bad mass is exactly the aggregate of the actual
history-dependent receipt games. Each receipt runs on the residual of its
first history. The shape hypothesis identifies the concrete schedules, not
their probabilities or branch states. -/
theorem trial_badAtTable (proofTable : Q → V)
    (shape : ∀ m b, choose m = some b → D.chosenAddress ≠ D.oppositeAddress →
      suffix.forHistory m = source.confirm m (SenderProgramming.orient false D.oppositeAddress D.chosenAddress)) :
    (trial D choose source secrets pre suffix).badAtTable S proofTable =
      ∑ m, source.badWeight S secrets pre.mr pre.proof (D.current (choose m),proofTable) m
        (D.launch (choose m)) (pre.branch (D.original,proofTable) m) := by
  let G := observation D choose pre suffix
  let score (m : M) (t : T) :=
    if falseAccept S proofTable (frameFor D source secrets (choose m) m t) then
      ‖MeasuredQueries.branch (ProofInterface.Tables.encode (D.current (choose m),proofTable) pre.mr pre.proof)
        (pre.branch (D.original,proofTable) m) (suffix.forHistory m) t‖ ^ 2
    else 0
  calc
    _ = ∑ mt : M × T, score mt.1 mt.2 := by
      unfold Trial.badAtTable
      apply Fintype.sum_equiv G.labels _ _
      intro h
      have branch := trial_branch D choose source secrets pre suffix proofTable h
      change G.before.branch pre.mr pre.proof proofTable pre.state h =
        MeasuredQueries.branch (ProofInterface.Tables.encode (D.current (choose (G.labels h).1),proofTable) pre.mr pre.proof)
          (pre.branch (D.original,proofTable) (G.labels h).1) (suffix.forHistory (G.labels h).1) (G.labels h).2 at branch
      change (if falseAccept S proofTable (frameFor D source secrets (choose (G.labels h).1) (G.labels h).1 (G.labels h).2) then
        ‖G.before.branch pre.mr pre.proof proofTable pre.state h‖ ^ 2 else 0) = score (G.labels h).1 (G.labels h).2
      rw [branch]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro m _
      dsimp only [score]
      cases chosen : choose m with
      | none => simp [frameFor, falseAccept, FixedFlight.launch,
          FlightReplay.badWeight]
      | some b =>
        by_cases different : D.chosenAddress ≠ D.oppositeAddress
        · simp [frameFor, different, FixedFlight.launch,
            FlightReplay.badWeight, orient_distinct different false, shape m b chosen different]
        · have equal := of_not_not different
          simp [frameFor, equal, falseAccept, FixedFlight.launch,
            FlightReplay.badWeight]

end Flight

end EchoOT.SenderSoundPrefix
