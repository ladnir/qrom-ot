module

public import EchoOT.NativeVirtualCoupling
import all EchoOT.LocalUC

/-! A private simulator prelude at an active side turn preserves the outer scheduler. -/

public section
namespace EchoOT.NativeVirtualPrelude

open LocalUC NativeVirtualCoupling HonestSimulation.Role Finset
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T R : Type} [Fintype R]

abbrev BeforeSide (O : Oracle) (n : ℕ) (T : Type) := Cursor O n T → T × O.Table n

@[expose] def BeforeSide.identity : BeforeSide O n T := fun s => (s.endpoint,s.table)

@[expose] def prepared (pre : BeforeSide O n T) (s : Cursor O n T) : Cursor O n T :=
  let (state,table) := pre s
  { s with endpoint := state, table := table }

variable (Z A : Controller O) (M : Endpoint O n T) (step : VirtualStepper O n T)
  (pre : BeforeSide O n T) (pub : Word)

/-- Before a live wrapped activation, run the simulator's private prelude.
An exhausted wrapped actor cannot trigger that prelude. The already
measured command, including the actor's last command, always takes effect. -/
noncomputable def accept (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) : ℝ :=
  match owner : s.next with
  | .environment =>
    if _left : s.envLeft = 0 then 0 else
      let x := Z.read n (frame pub s.mail)
      ∑ o, let v' := envBranch Z A x s.table o v
        match h : envStep M s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => accept t v'
  | .side =>
    if _left : s.sideLeft = 0 then accept (exitSide s) v
    else
      let t := prepared pre s
      let x := A.read n (frame pub t.mail)
      ∑ o, accept (step.step t (SideAction.decode (List.ofFn o))) (sideBranch Z A x t.table o v)
termination_by s.rank
decreasing_by
  · exact envStep_rank M s _ owner _left h
  · simp [Cursor.rank, owner]
  · exact step.rank (prepared pre s) _ owner _left

theorem environment (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) (owner : s.next = .environment) :
    accept Z A M step pre pub s v = if s.envLeft = 0 then 0 else
      let x := Z.read n (frame pub s.mail)
      ∑ o, let v' := envBranch Z A x s.table o v
        match envStep M s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => accept Z A M step pre pub t v' := by
  rw [accept.eq_1]
  split
  · by_cases left : s.envLeft = 0
    · simp [left]
    · simp only [left, ↓reduceIte, ↓reduceDIte]
      apply Finset.sum_congr rfl
      intro o _
      cases envStep M s (EnvAction.decode (List.ofFn o)) <;> rfl
  · rename_i other
    rw [owner] at other
    cases other

theorem side (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) (owner : s.next = .side) :
    accept Z A M step pre pub s v = if s.sideLeft = 0 then
      accept Z A M step pre pub (exitSide s) v
    else
      let t := prepared pre s
      let x := A.read n (frame pub t.mail)
      ∑ o, accept Z A M step pre pub (step.step t (SideAction.decode (List.ofFn o))) (sideBranch Z A x t.table o v) := by
  rw [accept.eq_1]
  split
  · rename_i other
    rw [owner] at other
    cases other
  · by_cases left : s.sideLeft = 0 <;> simp [left]

/-- Complete a private prelude once, immediately before the same native turn. -/
theorem accept_prepared (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R))
    (owner : s.next = .side) (live : s.sideLeft ≠ 0)
    (settled : prepared pre (prepared pre s) = prepared pre s) :
    accept Z A M step pre pub s v = accept Z A M step pre pub (prepared pre s) v := by
  have next : (prepared pre s).next = .side := owner
  have clk : (prepared pre s).sideLeft ≠ 0 := live
  rw [side Z A M step pre pub s v owner,side Z A M step pre pub (prepared pre s) v next]
  simp only [live,clk,↓reduceIte]
  let x := A.read n (frame pub s.mail)
  change (∑ o : A.Outcome n x, accept Z A M step pre pub (step.step (prepared pre s) (SideAction.decode (List.ofFn o)))
      (sideBranch Z A x (prepared pre s).table o v)) =
    ∑ o : A.Outcome n x, accept Z A M step pre pub (step.step (prepared pre (prepared pre s)) (SideAction.decode (List.ofFn o)))
      (sideBranch Z A x (prepared pre (prepared pre s)).table o v)
  rw [settled]

theorem identity_eq (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M step BeforeSide.identity pub s v = virtualAccept Z A M step pub s v := by
  cases owner : s.next with
  | environment =>
    rw [environment Z A M step BeforeSide.identity pub s v owner,virtual_environment Z A M step pub s v owner]
    by_cases exhausted : s.envLeft = 0
    · simp only [exhausted,↓reduceIte]
    · simp only [exhausted,↓reduceIte]
      apply sum_congr rfl
      intro o _
      cases move : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done => rfl
      | resume t =>
        have diminished := envStep_rank M s _ owner exhausted move
        exact identity_eq t _
  | side =>
    rw [side Z A M step BeforeSide.identity pub s v owner,virtual_side Z A M step pub s v owner]
    by_cases exhausted : s.sideLeft = 0
    · simp only [exhausted,↓reduceIte]
      have diminished : (exitSide s).rank < s.rank := by simp [Cursor.rank,owner]
      exact identity_eq (exitSide s) v
    · simp only [exhausted,↓reduceIte,prepared,BeforeSide.identity]
      apply sum_congr rfl
      intro o _
      have diminished := step.rank s (SideAction.decode (List.ofFn o)) owner exhausted
      exact identity_eq _ _
termination_by s.rank
decreasing_by all_goals assumption

set_option maxHeartbeats 1000000 in
theorem bounds (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    0 ≤ accept Z A M step pre pub s v ∧ accept Z A M step pre pub s v ≤ ‖v‖ ^ 2 := by
  refine accept.induct Z A M step pre pub
    (fun s v => 0 ≤ accept Z A M step pre pub s v ∧ accept Z A M step pre pub s v ≤ ‖v‖ ^ 2)
    ?_ ?_ ?_ ?_ s v
  · intro s v owner left
    simp [environment Z A M step pre pub s v owner,left]
  · intro s v owner left x ih
    let score (o : Z.Outcome n x) :=
      let v' := envBranch Z A x s.table o v
      match envStep M s (EnvAction.decode (List.ofFn o)) with
      | .done b => if b then ‖v'‖ ^ 2 else 0
      | .resume t => accept Z A M step pre pub t v'
    have bound (o : Z.Outcome n x) : 0 ≤ score o ∧ score o ≤ ‖envBranch Z A x s.table o v‖ ^ 2 := by
      cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done b => cases b <;> simp [score,h]
      | resume t => simpa only [score,h] using ih o t h
    simp only [environment Z A M step pre pub s v owner,left,↓reduceIte]
    change 0 ≤ (∑ o, score o) ∧ (∑ o, score o) ≤ _
    exact ⟨sum_nonneg (fun o _ => (bound o).1),
      (sum_le_sum fun o _ => (bound o).2).trans_eq (envBranch_total Z A x s.table v)⟩
  · intro s v owner left ih
    simpa only [side Z A M step pre pub s v owner,left,↓reduceIte] using ih
  · intro s v owner left t x ih
    simp only [side Z A M step pre pub s v owner,left,↓reduceIte]
    exact ⟨sum_nonneg (fun o _ => (ih o).1),
      (sum_le_sum fun o _ => (ih o).2).trans_eq (sideBranch_total Z A x t.table v)⟩

theorem accept_smul (z : ℂ) (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M step pre pub s (z • v) = ‖z‖ ^ 2 * accept Z A M step pre pub s v := by
  cases owner : s.next with
  | environment =>
    rw [environment Z A M step pre pub s (z • v) owner,environment Z A M step pre pub s v owner]
    by_cases left : s.envLeft = 0
    · simp [left]
    · simp only [left,↓reduceIte,mul_sum]
      apply sum_congr rfl
      intro o _
      have state : envBranch Z A _ s.table o (z • v) = z • envBranch Z A _ s.table o v := by
        simp [envBranch,Controller.branch]
      rw [state]
      cases move : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done b => cases b <;> simp [norm_smul,mul_pow]
      | resume t =>
        have diminished := envStep_rank M s _ owner left move
        exact accept_smul z t _
  | side =>
    rw [side Z A M step pre pub s (z • v) owner,side Z A M step pre pub s v owner]
    by_cases left : s.sideLeft = 0
    · simp only [left,↓reduceIte]
      have diminished : (exitSide s).rank < s.rank := by simp [Cursor.rank,owner]
      exact accept_smul z _ _
    · simp only [left,↓reduceIte,mul_sum]
      apply sum_congr rfl
      intro o _
      have state : sideBranch Z A _ (prepared pre s).table o (z • v) =
          z • sideBranch Z A _ (prepared pre s).table o v := by simp [sideBranch,Controller.branch]
      rw [state]
      have diminished : (step.step (prepared pre s) (SideAction.decode (List.ofFn o))).rank < s.rank :=
        step.rank (prepared pre s) _ owner left
      exact accept_smul z _ _
termination_by s.rank
decreasing_by all_goals assumption

/-- If preparation has completed on an invariant set of cursors, the same
ordinary endpoint and wrapped side accept on that full continuation. -/
theorem agrees_after (N : Endpoint O n T) (live : Cursor O n T → Prop)
    (env_eq : ∀ s a, live s → envStep M s a = envStep N s a)
    (env : ∀ s a t, live s → envStep N s a = .resume t → live t)
    (halt : ∀ s, live s → live (exitSide s))
    (ready : ∀ s, live s → prepared pre s = s)
    (normal : ∀ s a, live s → step.step s a = sideStep N s a)
    (keeps : ∀ s a, live s → live (sideStep N s a))
    (s : Cursor O n T) (h : live s) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M step pre pub s v = LocalUC.accept Z A N pub s v := by
  cases owner : s.next with
  | environment =>
    rw [environment Z A M step pre pub s v owner,accept_environment Z A N pub s v owner]
    by_cases left : s.envLeft = 0
    · simp [left]
    · simp only [left,↓reduceIte]
      apply sum_congr rfl
      intro o _
      rw [env_eq _ _ h]
      cases move : envStep N s (EnvAction.decode (List.ofFn o)) with
      | done b => rfl
      | resume t =>
        have diminished := envStep_rank N s _ owner left move
        exact agrees_after N live env_eq env halt ready normal keeps t (env _ _ _ h move) _
  | side =>
    rw [side Z A M step pre pub s v owner,accept_side Z A N pub s v owner]
    by_cases left : s.sideLeft = 0
    · simp only [left,↓reduceIte]
      have diminished : (exitSide s).rank < s.rank := by simp [Cursor.rank,owner]
      simpa only [exitSide,left] using agrees_after N live env_eq env halt ready normal keeps _ (halt _ h) v
    · simp only [left,↓reduceIte,ready _ h,normal _ _ h]
      apply sum_congr rfl
      intro o _
      have diminished := sideStep_rank N s (SideAction.decode (List.ofFn o)) owner left
      exact agrees_after N live env_eq env halt ready normal keeps _ (keeps _ _ h) _
termination_by s.rank
decreasing_by all_goals assumption

end EchoOT.NativeVirtualPrelude
