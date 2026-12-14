module

public import EchoOT.NativeVirtualPrelude
public import EchoOT.NativeCutMap
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.LocalUC

/-! Stop at a pending measured command and resume the interactive simulator on exactly that branch. -/

public section
namespace EchoOT.NativeVirtualPrelude

open LocalUC NativeReplay NativeVirtualCoupling HonestSimulation HonestSimulation.Role Finset
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T U R : Type} [Fintype R]
variable (Z A : Controller O) (M : Endpoint O n U) (step : VirtualStepper O n U)
  (pre : BeforeSide O n U) (pub : Word) (f : T → U)

def mapProgress : Progress O n T → Progress O n U
  | .done b => .done b
  | .resume s => .resume (cursorMap f s)

noncomputable def fillCut : Leaf O n T → World Z A (R := R) n → ℝ
  | .output bit, v => if bit then ‖v‖ ^ 2 else 0
  | .exhausted, _ => 0
  | .pending s (.environment a), v =>
    match envStep M (cursorMap f s) a with
    | .done b => if b then ‖v‖ ^ 2 else 0
    | .resume t => accept Z A M step pre pub t v
  | .pending s (.side a), v => accept Z A M step pre pub (step.step (cursorMap f s) a) v

variable (N : Endpoint O n T) (stop : Cursor O n T → Request → Bool)

set_option maxHeartbeats 700000 in
/-- A cold router may omit simulator state before an issued command as long
as each actual continuing port preserves its decoding and cursor. The
branch residual is passed directly into `fillCut`. -/
theorem cutScore (valid : Cursor O n T → Prop)
    (cold : ∀ s, valid s → s.next = .side → s.sideLeft ≠ 0 → prepared pre (cursorMap f s) = cursorMap f s)
    (env : ∀ s a, valid s → stop s (.environment a) = false →
      envStep M (cursorMap f s) a = mapProgress f (envStep N s a))
    (keepEnv : ∀ s a t, valid s → stop s (.environment a) = false → envStep N s a = .resume t → valid t)
    (wrapped : ∀ s a, valid s → stop s (.side a) = false →
      step.step (cursorMap f s) a = cursorMap f (sideStep N s a))
    (keepSide : ∀ s a, valid s → stop s (.side a) = false → valid (sideStep N s a))
    (inactive : ∀ s, valid s → valid (exitSide s))
    (fuel : ℕ) (s : Cursor O n T) (h : valid s) (v : World Z A (R := R) n) (enough : s.rank < fuel) :
    (NativeReplay.run Z A N pub stop fuel s).score (fillCut Z A M step pre pub f) v =
      accept Z A M step pre pub (cursorMap f s) v := by
  induction fuel generalizing s v with
  | zero => omega
  | succ fuel ih =>
    cases owner : s.next with
    | environment =>
      rw [NativeVirtualPrelude.environment Z A M step pre pub (cursorMap f s) v owner]
      by_cases clock : s.envLeft = 0
      · simp [NativeReplay.runWith,owner,clock,Tree.score,fillCut,cursorMap]
      · have live : (cursorMap f s).envLeft ≠ 0 := clock
        simp only [NativeReplay.runWith,owner,clock,live,↓reduceIte,Tree.score,nativeEmitters,environment_residual]
        apply sum_congr rfl
        intro o _
        let a := EnvAction.decode (List.ofFn o)
        let v' := envBranch Z A (Z.read n (frame pub s.mail)) s.table o v
        change (routeNode N stop s (.environment a) (NativeReplay.run Z A N pub stop fuel)).score
          (fillCut Z A M step pre pub f) v' =
          (match envStep M (cursorMap f s) a with
            | .done b => if b then ‖v'‖ ^ 2 else 0
            | .resume t => accept Z A M step pre pub t v')
        by_cases cut : stop s (.environment a) = true
        · rw [routeNode,ite_eq_left cut]
          rfl
        · have off := Bool.eq_false_of_not_eq_true cut
          rw [routeNode,ite_eq_right cut,Request.route,env s a h off]
          cases move : envStep N s a with
          | done bit => rfl
          | resume t =>
            have diminished := envStep_rank N s a owner clock move
            exact ih t (keepEnv _ _ _ h off move) _ (by omega)
    | side =>
      rw [NativeVirtualPrelude.side Z A M step pre pub (cursorMap f s) v owner]
      by_cases clock : s.sideLeft = 0
      · have zclock : (cursorMap f s).sideLeft = 0 := clock
        simp only [NativeReplay.runWith,owner,clock,zclock,↓reduceIte]
        have diminished : (exitSide s).rank < s.rank := by simp [Cursor.rank,owner]
        simpa only [exitSide,clock,cursorMap] using ih (exitSide s) (inactive s h) v (by omega)
      · have live : (cursorMap f s).sideLeft ≠ 0 := clock
        simp only [NativeReplay.runWith,owner,clock,live,↓reduceIte,Tree.score,nativeEmitters,side_residual,
          cold s h owner clock]
        apply sum_congr rfl
        intro o _
        let a := SideAction.decode (List.ofFn o)
        let v' := sideBranch Z A (A.read n (frame pub s.mail)) s.table o v
        change (routeNode N stop s (.side a) (NativeReplay.run Z A N pub stop fuel)).score
          (fillCut Z A M step pre pub f) v' = accept Z A M step pre pub (step.step (cursorMap f s) a) v'
        by_cases cut : stop s (.side a) = true
        · rw [routeNode,ite_eq_left cut]
          rfl
        · have off := Bool.eq_false_of_not_eq_true cut
          rw [routeNode,ite_eq_right cut,Request.route,wrapped _ _ h off]
          have diminished := sideStep_rank N s a owner clock
          exact ih _ (keepSide _ _ h off) _ (by omega)

/-- The invariant also holds on every pending leaf, including zero-weight paths. -/
theorem pending_valid (valid : Cursor O n T → Prop)
    (keepEnv : ∀ s a t, valid s → stop s (.environment a) = false → envStep N s a = .resume t → valid t)
    (keepSide : ∀ s a, valid s → stop s (.side a) = false → valid (sideStep N s a))
    (inactive : ∀ s, valid s → valid (exitSide s))
    (fuel : ℕ) (s : Cursor O n T) (h : valid s) :
    (NativeReplay.run (R := R) Z A N pub stop fuel s).every (fun leaf => match leaf with
      | .pending t q => valid t ∧ Leaf.validCut stop (.pending t q)
      | _ => True) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [runWith,owner,clock,Tree.every]
      · simp only [runWith,owner,clock,↓reduceIte,Tree.every]
        intro o
        let a := EnvAction.decode (List.ofFn o)
        change (routeNode N stop s (.environment a) _).every _
        unfold routeNode
        split
        · exact ⟨h,‹_›,owner,clock⟩
        · rename_i notCut
          have off := Bool.eq_false_of_not_eq_true notCut
          simp only [Request.route]
          cases go : envStep N s a with
          | done b => trivial
          | resume t => exact ih t (keepEnv s a t h off go)
    | side =>
      by_cases clock : s.sideLeft = 0
      · simpa only [runWith,owner,clock,↓reduceIte,exitSide] using ih (exitSide s) (inactive s h)
      · simp only [runWith,owner,clock,↓reduceIte,Tree.every]
        intro o
        let a := SideAction.decode (List.ofFn o)
        change (routeNode N stop s (.side a) _).every _
        unfold routeNode
        split
        · exact ⟨h,‹_›,owner,clock⟩
        · rename_i notCut
          exact ih _ (keepSide s a h (Bool.eq_false_of_not_eq_true notCut))

end EchoOT.NativeVirtualPrelude
