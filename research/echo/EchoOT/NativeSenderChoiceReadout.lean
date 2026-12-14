module

public import EchoOT.NativeSenderChoiceSuffix
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature

/-!
# A terminal readout for the native corrupt-sender suffix

The suffix uses the same padded carrier and scratch buses as the prefix.
Its fixed output register records the whole padded transcript. Both the
first-flight programming game and an exact native suffix can use this
isometric continuation.
-/

public section

namespace EchoOT.NativeSenderChoiceReadout

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplaySharedActivation NativeReplayTimeline NativeReplayFlatten NativeReplaySignature
open SenderProgramming Finset
open scoped BigOperators Classical

variable {K Q V Pad : ℕ → Type}
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ)
variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (physical : D.oracle.Address i) (logical : K i) (budget : ℕ)

abbrev Registers := ProofInterface.Workspace (K i) (Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth
abbrev Basis := MeasuredQueries.Basis (K i ⊕ Q i) (D i).answerWidth (NativeSenderChoice.PrefixWork (R := R) D i fits)
abbrev Hist (W n : ℕ) := History (LocalUC.Bits W) n
abbrev Out (budget : ℕ) := Hist W budget × Basis (R := R) D i fits

variable {B : Type} (program : Timeline fits (Ref W R) B)

noncomputable def schedule :
    MeasuredQueries.Schedule (K i ⊕ Q i) (D i).answerWidth (NativeSenderChoice.PrefixWork (R := R) D i fits)
      (Hist W budget) :=
  DomainQuery.lower (.inl logical) (NativeOracleSchedule.address D i) (fun _ => 0)
    (program.schedule (fun _ => false) physical budget)

noncomputable def readout (G : ProofInterface.Tables (K i) (Q i) (V i)) :
    Registers (R := R) D i fits →ₗᵢ[ℂ] EuclideanSpace ℂ (Out (R := R) D i fits budget) :=
  MeasuredQueries.readout (schedule D i fits physical logical budget program)
    (G.encode (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))

noncomputable def accepted (select : B → Bool) (h : Hist W budget) : Bool :=
  (state (Script.control (fun _ : Fin W => false)) program h).result.any select

noncomputable def event (select : B → Bool) : Finset (Out (R := R) D i fits budget) :=
  univ.filter fun hu => accepted D i fits budget program select hu.1

noncomputable def attach (v : Space fits (Ref W R)) : Registers (R := R) D i fits :=
  DomainQuery.attach (.inl logical : K i ⊕ Q i) (DomainQuery.scale (D i).answerWidth)
    (DomainQuery.attach physical (DomainQuery.scale (D i).answerWidth) v)

theorem readout_exact (H : D.oracle.Table i) (covers : program.within budget) (select : B → Bool)
    (v : Space fits (Ref W R)) :
    measureProb (readout D i fits physical logical budget program (D.tables i H)
        (attach D i fits physical logical v)) (event D i fits budget program select) =
      program.evaluate (sessionTable D.oracle i H) (fun b u => if select b then ‖u‖ ^ 2 else 0) v := by
  let P := schedule D i fits physical logical budget program
  let table := ProofInterface.Tables.encode (D.tables i H) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  let input := attach D i fits physical logical v
  have counts :
      measureProb (readout D i fits physical logical budget program (D.tables i H) input)
          (event D i fits budget program select) =
        ∑ h : Hist W budget, if accepted D i fits budget program select h then
          ‖MeasuredQueries.branch table input P h‖ ^ 2 else 0 := by
    simp only [measureProb, event, sum_filter]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro h _
    by_cases yes : accepted D i fits budget program select h = true
    · simp only [yes, ↓reduceIte]
      rw [EuclideanSpace.norm_sq_eq]
      apply sum_congr rfl
      intro z _
      exact congrArg (fun u : Registers (R := R) D i fits => ‖u z‖ ^ 2)
        (MeasuredQueries.readout_residual P table input h)
    · simp [yes]
  rw [counts]
  let weight := fun b => if select b then (1:ℝ) else 0
  have exactWeights := Script.schedule_weight (fun _ : Fin W => false) (sessionTable D.oracle i H)
    program physical budget covers weight v
  have term : (fun (b : B) (u : Space fits (Ref W R)) => if select b then ‖u‖ ^ 2 else 0) =
      (fun b u => weight b * ‖u‖ ^ 2) := by
    funext b u
    cases selected : select b <;> simp [weight,selected]
  rw [term, exactWeights]
  apply sum_congr rfl
  intro h _
  have encoded : NativeOracleSchedule.native D i H = sessionTable D.oracle i H := by
    unfold NativeOracleSchedule.native sessionTable
    rfl
  dsimp only [table,input,P]
  simp only [schedule, attach, NativeOracleSchedule.branch_domains, DomainQuery.norm_attach, encoded]
  unfold accepted
  cases (state (Script.control (fun _ : Fin W => false)) program h).result with
  | none => simp
  | some b => cases outcome : select b <;> simp [weight,outcome]

section Native

open NativeSenderChoice NativeSenderChoiceFlight

variable (I : Instance D.oracle) (pub : I.Public i) (Z A : Controller D.oracle) (room : Room Z A i W)
variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))

/-- The complete native suffix after installing a supplied flight. A missing
first flight preserves the leaf result already produced by the environment. -/
noncomputable def suffix (G' : D.oracle.Table i) (b : Option (StartResult D i I pub)) (p : Flight (I.K i)) :
    Timeline fits (Ref W R) (Result (Actual D i I pub G')) :=
  match b with
  | none | some .exhausted => .terminal .exhausted
  | some (.output accepted) => .terminal (.output accepted)
  | some (.pending s _) =>
    let cursor := Snapshot.capture (install D i I pub G ρ σ G' s p)
    NativeReplayScheduler.run (I.real i {0} pub G') fits Z A (I.publicWord i {0} pub)
      room (fun _ _ => false) (cursor.rank+1) cursor

def suffixBudget (cap : ℕ) : ℕ :=
  (2 * Z.activations.eval i + A.activations.eval i + 2) * (cap+4)

omit [∀ j, DecidableEq (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
theorem suffix_within (G' : D.oracle.Table i) (b : Option (StartResult D i I pub)) (p : Flight (I.K i))
    (cap : ℕ) (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap)
    (clocks : ∀ s q, b = some (.pending s q) →
      s.envLeft ≤ Z.activations.eval i ∧ s.sideLeft ≤ A.activations.eval i) :
    (suffix (R := R) D i fits I pub Z A room G ρ σ G' b p).within (suffixBudget D i Z A cap) := by
  cases b with
  | none => trivial
  | some b =>
    cases b with
    | output | exhausted => trivial
    | pending s q =>
      obtain ⟨ze,ae⟩ := clocks s q rfl
      let cursor := Snapshot.capture (install D i I pub G ρ σ G' s p)
      have roomAt := NativeReplayScheduler.run_within (R := R) (I.real i {0} pub G') fits Z A
        (I.publicWord i {0} pub) room (fun _ _ => false) (cursor.rank+1) cursor cap zCap aCap
      apply Script.within_mono _ roomAt
      unfold suffixBudget
      apply Nat.mul_le_mul_right
      change 2 * (s.envLeft - 1) + s.sideLeft + (if s.next = .side then 1 else 0) + 1 ≤ _
      have activation : s.envLeft - 1 ≤ Z.activations.eval i := (Nat.sub_le _ _).trans ze
      have owner : (if s.next = .side then 1 else 0) ≤ 1 := by split <;> omega
      omega

omit [∀ j, DecidableEq (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
theorem suffix_native (G' : D.oracle.Table i) (s : Snapshot (Short D i I pub)) (q : Request)
    (p : Flight (I.K i)) (v : World Z A (R := R) i) :
    (suffix (R := R) D i fits I pub Z A room G ρ σ G' (some (.pending s q)) p).evaluate
        (sessionTable D.oracle i G') (fun b u => if b.accepted then ‖u‖ ^ 2 else 0)
        (environmentMemory fits Z A room.zMemory room.aMemory v) =
      resumeScore D i I pub G ρ σ Z A G' s p v := by
  simp only [suffix, resumeScore]
  rw [NativeReplayScheduler.evaluate_accept _ _ _ _ _ _ _ rfl]
  unfold install
  rfl

variable {M : Type}

/-- One continuation for every history and programmed key table. Its acceptance
event is the decision returned by the actual native suffix. -/
noncomputable def continuation
    (observe : M → Option (StartResult D i I pub)) (flight : Flight (K i) → Flight (I.K i)) :
    SenderProgramming.Continuation (K i) (Q i) (V i) (NativeSenderChoice.PrefixWork (R := R) D i fits)
      M (Out (R := R) D i fits budget) (D i).answerWidth where
  post H m p := readout D i fits physical logical budget
    (suffix (R := R) D i fits I pub Z A room G ρ σ ((D.tables i).symm H) (observe m) (flight p)) H
  event H m p := event D i fits budget
    (suffix (R := R) D i fits I pub Z A room G ρ σ ((D.tables i).symm H) (observe m) (flight p))
    Result.accepted

theorem continuation_accept
    (observe : M → Option (StartResult D i I pub)) (flight : Flight (K i) → Flight (I.K i))
    (G' : D.oracle.Table i) (m : M) (p : Flight (K i)) (s : Snapshot (Short D i I pub)) (q : Request)
    (issued : observe m = some (.pending s q))
    (covers : (suffix (R := R) D i fits I pub Z A room G ρ σ G' (observe m) (flight p)).within budget)
    (v : World Z A (R := R) i) :
    (continuation (R := R) D i fits physical logical budget I pub Z A room G ρ σ observe flight).accept
        (D.tables i G') m p (attach D i fits physical logical
          (environmentMemory fits Z A room.zMemory room.aMemory v)) =
      resumeScore D i I pub G ρ σ Z A G' s (flight p) v := by
  simp only [SenderProgramming.Continuation.accept, continuation]
  let check (U : D.oracle.Table i) : Prop :=
    let P := suffix (R := R) D i fits I pub Z A room G ρ σ U (observe m) (flight p)
    measureProb (readout D i fits physical logical budget P (D.tables i G')
      (attach D i fits physical logical (environmentMemory fits Z A room.zMemory room.aMemory v)))
        (event D i fits budget P Result.accepted) = resumeScore D i I pub G ρ σ Z A G' s (flight p) v
  change check ((D.tables i).symm (D.tables i G'))
  rw [(D.tables i).symm_apply_apply]
  unfold check
  dsimp only
  rw [readout_exact D i fits physical logical budget _ G' covers, issued]
  exact suffix_native D i fits I pub Z A room G ρ σ G' s q (flight p) v

/-- Evaluating the continuation on its restored native input produces the
same terminal readout as its explicit suffix script. -/
theorem continuation_evaluate
    (observe : M → Option (StartResult D i I pub)) (flight : Flight (K i) → Flight (I.K i))
    (G' : D.oracle.Table i) (m : M) (p : Flight (K i))
    (covers : (suffix (R := R) D i fits I pub Z A room G ρ σ G' (observe m) (flight p)).within budget)
    (v : World Z A (R := R) i) :
    (continuation (R := R) D i fits physical logical budget I pub Z A room G ρ σ observe flight).accept
        (D.tables i G') m p (attach D i fits physical logical
          (environmentMemory fits Z A room.zMemory room.aMemory v)) =
      (suffix (R := R) D i fits I pub Z A room G ρ σ G' (observe m) (flight p)).evaluate
        (sessionTable D.oracle i G') (fun b u => if b.accepted then ‖u‖ ^ 2 else 0)
        (environmentMemory fits Z A room.zMemory room.aMemory v) := by
  simp only [SenderProgramming.Continuation.accept, continuation]
  let check (U : D.oracle.Table i) : Prop :=
    let P := suffix (R := R) D i fits I pub Z A room G ρ σ U (observe m) (flight p)
    measureProb (readout D i fits physical logical budget P (D.tables i G')
      (attach D i fits physical logical (environmentMemory fits Z A room.zMemory room.aMemory v)))
        (event D i fits budget P Result.accepted) =
      (suffix (R := R) D i fits I pub Z A room G ρ σ G' (observe m) (flight p)).evaluate
        (sessionTable D.oracle i G') (fun b u => if b.accepted then ‖u‖ ^ 2 else 0)
        (environmentMemory fits Z A room.zMemory room.aMemory v)
  change check ((D.tables i).symm (D.tables i G'))
  rw [(D.tables i).symm_apply_apply]
  exact readout_exact _ _ _ _ _ _ _ G' covers _ _

end Native

end EchoOT.NativeSenderChoiceReadout
