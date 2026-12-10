module

public import EchoOT.PackedNativePrefix
public import EchoOT.NativeSenderChoiceState
public import EchoOT.MeasuredFirstFlight
import all EchoOT.NativeReplayTimeline
import all EchoOT.NativeOracleSchedule

/-! Consecutive measured schedules reuse the same two query buses. The output
label copies a classical event from the history, with every retained amplitude
preserved for the next stage, even when its input has subunit norm. -/
public section
namespace EchoOT.NativeStage
open NativeReplayTimeline NativeReplayFlatten MeasuredQueries NativeOracleSchedule
open scoped BigOperators Classical

variable {K Q V Pad : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Nonempty (K i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) {Z X B : Type} [Fintype Z] [Fintype X]
  (idle : X) (a : D.oracle.Address i) (k : K i) (cap : ℕ)
abbrev WorkSpace (Z : Type) := DomainQuery.Logical (D.oracle.Address i)
  (Work (D.oracle.Address i) Z (D i).answerWidth) (D i).answerWidth
abbrev State (Z : Type) [Fintype Z] := Hybrid.Registers (K i ⊕ Q i) (D i).answerWidth (WorkSpace D i Z)
abbrev Physical (Z : Type) [Fintype Z] := Hybrid.Registers (D.oracle.Address i) (D i).answerWidth Z

noncomputable def prepare (u : Physical D i Z) : State D i Z :=
  DomainQuery.attach (.inl k) (DomainQuery.scale (D i).answerWidth)
    (DomainQuery.attach a (DomainQuery.scale (D i).answerWidth) u)

variable (s : Script (D.oracle.Address i) Z X (D i).answerWidth B)

noncomputable def schedule : Schedule (K i ⊕ Q i) (D i).answerWidth (WorkSpace D i Z) (History X cap) :=
  DomainQuery.lower (.inl k) (address D i) (fun _ => 0) (s.schedule idle a cap)

theorem branch_eq (H : D.oracle.Table i) (u : Physical D i Z) (h : History X cap) :
    branch (ProofInterface.Tables.encode (D.tables i H) (mr D i) (proof D i)) (prepare D i a k u)
      (schedule D i idle a k cap s) h =
      prepare D i a k (residual (Script.control idle) s (native D i H) u h) := by
  unfold schedule
  unfold prepare
  rw [branch_domains]
  unfold Script.schedule
  rw [flatten_branch_at]

variable {L : Type} [Fintype L] [DecidableEq L] (classify : Option B → L)

noncomputable def tag (h : History X cap) : L :=
  classify (state (Script.control idle) s h).result

noncomputable def marked : Schedule (K i ⊕ Q i) (D i).answerWidth (WorkSpace D i Z) (History X cap × L) :=
  .localStep (schedule D i idle a k cap s) (fun h => MeasuredFirstFlight.mark (tag D i idle cap s classify h))

theorem marked_queries : queries (marked D i idle a k cap s classify) = cap := by
  change queries (DomainQuery.lower _ _ _ _) = _
  rw [DomainQuery.queries_lower, Script.schedule_queries]

theorem marked_branch (H : D.oracle.Table i) (u : Physical D i Z) (h : History X cap) (l : L) :
    branch (ProofInterface.Tables.encode (D.tables i H) (mr D i) (proof D i)) (prepare D i a k u)
      (marked D i idle a k cap s classify) (h,l) =
      if l = tag D i idle cap s classify h then
        prepare D i a k (residual (Script.control idle) s (native D i H) u h) else 0 := by
  change ClassicalPort.residual l (MeasuredFirstFlight.mark _ (branch _ _ (schedule D i idle a k cap s) h)) = _
  rw [MeasuredFirstFlight.residual_mark, branch_eq]

/-- Sum over the unique genuine tag at every history. Continuations may depend
on the whole history and use arbitrary quantum residuals. -/
theorem sum_marked (H : D.oracle.Table i) (u : Physical D i Z)
    (read : History X cap → L → State D i Z → ℝ) (zero : ∀ h l, read h l 0 = 0) :
    (∑ t : History X cap × L, read t.1 t.2
      (branch (ProofInterface.Tables.encode (D.tables i H) (mr D i) (proof D i)) (prepare D i a k u)
        (marked D i idle a k cap s classify) t)) =
      ∑ h : History X cap, read h (tag D i idle cap s classify h)
        (prepare D i a k (residual (Script.control idle) s (native D i H) u h)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (tag D i idle cap s classify h)]
  · rw [marked_branch,ite_eq_left rfl]
  · intro l _ ne
    rw [marked_branch,ite_eq_right ne,zero]
  · simp

/-- For either source of the continuation's current table, amplitude readback is exact. -/
noncomputable def readback (u : State D i Z) : Physical D i Z :=
  NativeSenderChoiceState.dropBus a (NativeSenderChoiceState.dropBus (.inl k : K i ⊕ Q i) u)

theorem readback_prepare (u : Physical D i Z) :
    readback D i a k (prepare D i a k u) = u := by
  simp only [readback,prepare,NativeSenderChoiceState.dropBus_attach]

theorem evaluate (H : D.oracle.Table i) (u : Physical D i Z) (covers : s.within cap)
    (read : B → Physical D i Z → ℝ) (zero : ∀ b, read b 0 = 0) :
    s.evaluate (native D i H) read u =
      ∑ h : History X cap, ((state (Script.control idle) s h).result.map (fun b =>
        read b (readback D i a k (branch (ProofInterface.Tables.encode (D.tables i H) (mr D i) (proof D i))
          (prepare D i a k u) (schedule D i idle a k cap s) h)))).getD 0 := by
  rw [Script.schedule_evaluate idle _ s cap covers read zero u]
  simp only [branch_eq,readback_prepare]

/-- A Boolean terminal label selects all workspace basis outcomes on acceptance.
The padded schedule implements the same terminal test as the physical script. -/
theorem accept_marked (H : D.oracle.Table i) (u : Physical D i Z) (covers : s.within cap)
    (bit : B → Bool) :
    (∑ t : History X cap × Bool,
      Cslib.Quantum.measureProb
        (branch (ProofInterface.Tables.encode (D.tables i H) (mr D i) (proof D i)) (prepare D i a k u)
          (marked D i idle a k cap s (fun b => (b.map bit).getD false)) t)
        (if t.2 then Finset.univ else ∅)) =
    s.evaluate (native D i H) (fun b v => if bit b then ‖v‖ ^ 2 else 0) u := by
  let label (b : Option B) := (b.map bit).getD false
  let test (_ : History X cap) (l : Bool) (v : State D i Z) :=
    Cslib.Quantum.measureProb v (if l then Finset.univ else ∅)
  have empty (h : History X cap) (l : Bool) : test h l 0 = 0 := by
    cases l <;> simp [test,Cslib.Quantum.measureProb]
  rw [sum_marked D i idle a k cap s label H u test empty]
  rw [Script.schedule_evaluate idle _ s cap covers _ (by simp) u]
  apply Finset.sum_congr rfl
  intro h _
  unfold test tag label
  cases e : (state (Script.control idle) s h).result with
  | none => simp [Cslib.Quantum.measureProb]
  | some b =>
    cases hb : bit b
    · simp [hb,Cslib.Quantum.measureProb]
    · simp [hb,Cslib.Quantum.measureProb_univ,prepare,DomainQuery.norm_attach]

end EchoOT.NativeStage
