module

public import EchoOT.NativeReplayScheduler
public import EchoOT.NativeCutMap
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeCutMap

/-! Transport classical endpoint invariants through both native quantum controllers. -/
public section
namespace EchoOT.NativeReplayScheduler
open LocalUC NativeReplay NativeCutMap NativeReplayTimeline
variable {O : Oracle} {n W : ℕ} {T R : Type} [Fintype R] (M : Endpoint O n T)
  (P : T → Prop)

private theorem call_invariant (s : Cursor O n T) (p : Execution.Command M.In M.NetQ)
    (ok : P (M.route s.endpoint p).2) : P (call M s p).endpoint := by
  unfold call
  rcases h : M.route s.endpoint p with ⟨ans,st⟩
  simpa only [h,acknowledge] using ok

theorem dispatch_invariant (s t : Snapshot T) (q : Request) (h : dispatch M s q = .inr t)
    (prior : P s.endpoint)
    (step : ∀ cmd, decoded M q = some cmd → P (M.route s.endpoint cmd).2) : P t.endpoint := by
  unfold dispatch at h
  split at h
  · contradiction
  · rename_i c eq
    cases h
    change P c.endpoint
    cases q with
    | environment a =>
      cases a with
      | party j w =>
        cases d : M.partyInput.decode w with
        | none => simp [Request.route,envStep,routeWord,d,acknowledge] at eq; cases eq; exact prior
        | some x =>
          simp [Request.route,envStep,routeWord,d] at eq
          cases eq
          exact call_invariant M P _ _ (step _ (by simp [decoded,d]))
      | send | invalid => cases eq; exact prior
      | output => cases eq
    | side a =>
      cases a with
      | party j w =>
        cases d : M.partyInput.decode w with
        | none => simp [Request.route,sideStep,routeWord,d,acknowledge] at eq; cases eq; exact prior
        | some x =>
          simp [Request.route,sideStep,routeWord,d] at eq
          cases eq
          exact call_invariant M P _ _ (step _ (by simp [decoded,d]))
      | schedule w =>
        cases d : M.networkQuery.decode w with
        | none => simp [Request.route,sideStep,d,acknowledge] at eq; cases eq; exact prior
        | some x =>
          simp [Request.route,sideStep,d] at eq
          cases eq
          exact call_invariant M P _ _ (step _ (by simp [decoded,d]))
      | program w =>
        simp only [Request.route,sideStep] at eq
        split at eq <;> cases eq <;> exact prior
      | send | invalid | halt => cases eq; exact prior

variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z A : Controller O)
  (pub : Word) (room : Room Z A n W) (stop : Snapshot T → Request → Bool)

def Result.invariant : Result T → Prop
  | .pending s q => P s.endpoint ∧ stop s q = true
  | _ => True

theorem run_invariant (fuel : ℕ) (s : Snapshot T) (prior : P s.endpoint)
    (preserve : ∀ t q, P t.endpoint → stop t q = false →
      ∀ cmd, decoded M q = some cmd → P (M.route t.endpoint cmd).2) :
    (run (R := R) M fits Z A pub room stop fuel s).every (Result.invariant P stop) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    have routed (q : Request) :
        (route (R := R) M fits stop s q (run M fits Z A pub room stop fuel)).every (Result.invariant P stop) := by
      unfold route
      split
      · exact ⟨prior,‹_›⟩
      · rename_i notStopped
        cases h : dispatch M s q with
        | inl b => trivial
        | inr t => exact ih t (dispatch_invariant M P s t q h prior
            (preserve s q prior (Bool.eq_false_iff.mpr notStopped)))
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [run,owner,clock,Script.every,Result.invariant]
      · simp only [run,owner,clock,↓reduceIte]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _)
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [run,owner,clock,↓reduceIte]
        exact ih _ prior
      · simp only [run,owner,clock,↓reduceIte,Script.every]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _)

end EchoOT.NativeReplayScheduler
