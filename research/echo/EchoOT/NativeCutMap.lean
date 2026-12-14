module

public import EchoOT.NativeReplay
public import EchoOT.HonestSimulationContext
import all EchoOT.LocalUC
import all EchoOT.NativeReplay

/-!
# Transporting a stopped native computation across endpoint representations

Only the decoded commands strictly before the cut must agree. The stopped request
and the entire joint residual can then be supplied to a different continuation.
-/
public section
namespace EchoOT.NativeCutMap
open LocalUC NativeReplay HonestSimulation
variable {O : Oracle} {n : ℕ} {T U : Type}
variable (M : Endpoint O n T) (r : Route (U := U) M) (f : U → T)

def decoded : Request → Option (Execution.Command M.In M.NetQ)
  | .environment (.party i w) => (M.partyInput.decode w).map (.honestParty i)
  | .side (.party i w) => (M.partyInput.decode w).map (.corruptParty i)
  | .side (.schedule w) => (M.networkQuery.decode w).map .network
  | _ => none

private theorem call_map (s : Cursor O n U) (cmd : Execution.Command M.In M.NetQ)
    (aligned : M.route (f s.endpoint) cmd = Prod.map id f (r s.endpoint cmd)) :
    call M (cursorMap f s) cmd = cursorMap f (call (withRoute M r) s cmd) := by
  obtain ⟨ans,u,h⟩ : ∃ a u, r s.endpoint cmd = (a,u) := ⟨_,_,Prod.mk.eta.symm⟩
  rw [h] at aligned
  simp only [call, cursorMap, withRoute, aligned, h, Prod.map, acknowledge, id_eq]
  cases ans with
  | party o => cases o <;> rfl
  | network => rfl

theorem dispatch (s : Cursor O n U) (q : Request)
    (agree : ∀ cmd, decoded M q = some cmd →
      M.route (f s.endpoint) cmd = Prod.map id f (r s.endpoint cmd)) :
    q.route M (cursorMap f s) = progressMap f (q.route (withRoute M r) s) := by
  cases q with
  | environment a =>
    cases a with
    | output | send | invalid => rfl
    | party i w =>
      cases e : M.partyInput.decode w with
      | none => simp [Request.route, envStep, routeWord, withRoute, cursorMap, progressMap, e, acknowledge]
      | some x =>
        have h := call_map M r f {s with envLeft := s.envLeft - 1} (.honestParty i x)
          (agree _ (by simp [decoded,e]))
        simpa only [Request.route, envStep, routeWord, e, withRoute, progressMap,
          Progress.resume.injEq, cursorMap] using h
  | side a =>
    cases a with
    | send | halt | invalid => rfl
    | program w =>
      cases e : M.writes.bind (fun codec => codec.decode w) with
      | none => simp [Request.route,sideStep,withRoute,cursorMap,progressMap,e,acknowledge]
      | some entry => cases entry; simp [Request.route,sideStep,withRoute,cursorMap,progressMap,e,acknowledge]
    | party i w =>
      cases e : M.partyInput.decode w with
      | none => simp [Request.route,sideStep,routeWord,withRoute,cursorMap,progressMap,e,acknowledge]
      | some x =>
        have h := call_map M r f {s with sideLeft := s.sideLeft - 1} (.corruptParty i x)
          (agree _ (by simp [decoded,e]))
        simpa only [Request.route, sideStep, routeWord, e, withRoute, progressMap,
          Progress.resume.injEq, cursorMap] using h
    | schedule w =>
      cases e : M.networkQuery.decode w with
      | none => simp [Request.route,sideStep,withRoute,cursorMap,progressMap,e,acknowledge]
      | some x =>
        have h := call_map M r f {s with sideLeft := s.sideLeft - 1} (.network x)
          (agree _ (by simp [decoded,e]))
        simpa only [Request.route, sideStep, e, withRoute, progressMap,
          Progress.resume.injEq, cursorMap] using h

def leafMap : Leaf O n U → Leaf O n T
  | .output b => .output b
  | .exhausted => .exhausted
  | .pending s q => .pending (cursorMap f s) q

def map {W B B' : Type} [Fintype W] (g : B → B') : Tree W B → Tree W B'
  | .leaf b => .leaf (g b)
  | .observe (outcomes := _) c e next => .observe c e (fun o => map g (next o))

theorem score_map {W B B' : Type} [Fintype W] (g : B → B') (t : Tree W B)
    (read : B' → EuclideanSpace ℂ W → ℝ) (v : EuclideanSpace ℂ W) :
    (map g t).score read v = t.score (fun b => read (g b)) v := by
  induction t generalizing v with
  | leaf => rfl
  | observe c e next ih => simp only [map,Tree.score,ih]

variable (Z A : Controller O) {R : Type} [Fintype R]
theorem run_map (pub : Word) (stopT : Cursor O n T → Request → Bool)
    (stopU : Cursor O n U → Request → Bool)
    (cuts : ∀ s q, stopT (cursorMap f s) q = stopU s q)
    (agree : ∀ s q, stopU s q = false → ∀ cmd, decoded M q = some cmd →
      M.route (f s.endpoint) cmd = Prod.map id f (r s.endpoint cmd))
    (fuel : ℕ) (s : Cursor O n U) :
    run Z A M (R := R) pub stopT fuel (cursorMap f s) =
      map (leafMap f) (run Z A (withRoute M r) pub stopU fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have node (q : Request) :
        routeNode M stopT (cursorMap f s) q (run Z A M (R := R) pub stopT fuel) =
        map (leafMap f) (routeNode (withRoute M r) stopU s q (run Z A (withRoute M r) pub stopU fuel)) := by
      simp only [routeNode, cuts]
      by_cases h : stopU s q
      · simp [h,map,leafMap]
      · have eq := dispatch M r f s q (agree s q (Bool.eq_false_iff.mpr h))
        simp only [h, eq]
        cases v : q.route (withRoute M r) s with
        | done => rfl
        | resume u => exact ih u
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [runWith,cursorMap,owner,clock,map,leafMap]
      · simp only [runWith,cursorMap,owner,clock,↓reduceIte,map]
        congr 1; funext o; simpa only [cursorMap,owner] using node (.environment (EnvAction.decode (List.ofFn o)))
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [runWith,cursorMap,owner,clock,↓reduceIte]
        exact ih {s with next := .environment, mail := .inactive, sideLeft := 0}
      · simp only [runWith,cursorMap,owner,clock,↓reduceIte,map]
        congr 1; funext o; simpa only [cursorMap,owner] using node (.side (SideAction.decode (List.ofFn o)))
end EchoOT.NativeCutMap
