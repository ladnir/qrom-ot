module

public import EchoOT.LocalUC
import all EchoOT.LocalUC

/-!
# Retaining a private endpoint state in a native execution

Changing the representation of an endpoint state preserves the acceptance
probability when every routed command commutes with the state map. The two
actors retain their quantum state and continue on the same live oracle table.
-/

public section

namespace EchoOT.HonestSimulation

open LocalUC
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T U : Type}
variable (M : Endpoint O n T)

abbrev Route := U → Execution.Command M.In M.NetQ → Execution.Reply M.Out M.NetR × U

@[expose] def withRoute (route : Route (U := U) M) : Endpoint O n U where
  In := M.In
  Out := M.Out
  NetQ := M.NetQ
  NetR := M.NetR
  partyInput := M.partyInput
  partyOutput := M.partyOutput
  networkQuery := M.networkQuery
  networkReply := M.networkReply
  route := route
  writes := M.writes

@[expose] def cursorMap (f : U → T) (s : Cursor O n U) : Cursor O n T :=
  ⟨f s.endpoint, s.table, s.next, s.mail, s.envLeft, s.sideLeft⟩

@[expose] def progressMap (f : U → T) : Progress O n U → Progress O n T
  | .done b => .done b
  | .resume s => .resume (cursorMap f s)

variable (route : Route (U := U) M) (f : U → T)
variable (aligned : ∀ s q, M.route (f s) q = Prod.map id f (route s q))

include aligned in
theorem envStep_map (s : Cursor O n U) (action : EnvAction) :
    envStep M (cursorMap f s) action = progressMap f (envStep (withRoute M route) s action) := by
  cases action with
  | output _ | send _ | invalid => rfl
  | party i word =>
    change .resume (routeWord M {cursorMap f s with envLeft := s.envLeft - 1} (.honestParty i) word) =
      progressMap f (.resume (routeWord (withRoute M route) {s with envLeft := s.envLeft - 1} (.honestParty i) word))
    cases h : M.partyInput.decode word with
    | none => simp [routeWord, withRoute, h, progressMap, acknowledge, cursorMap]
    | some x =>
      cases eq : route s.endpoint (.honestParty i x) with
      | mk reply state =>
        have he := aligned s.endpoint (.honestParty i x)
        rw [eq] at he
        simp [routeWord, withRoute, h, call, cursorMap, he, eq, progressMap, acknowledge, encodeReply]
        rcases reply with out | reply
        · cases out <;> rfl
        · rfl

include aligned in
theorem sideStep_map (s : Cursor O n U) (action : SideAction) :
    sideStep M (cursorMap f s) action = cursorMap f (sideStep (withRoute M route) s action) := by
  cases action with
  | send _ | halt | invalid => rfl
  | party i word =>
    cases h : M.partyInput.decode word with
    | none => simp [sideStep, routeWord, withRoute, h, acknowledge, cursorMap]
    | some x =>
      cases eq : route s.endpoint (.corruptParty i x) with
      | mk reply state =>
        have he := aligned s.endpoint (.corruptParty i x)
        rw [eq] at he
        simp [sideStep, routeWord, withRoute, h, call, cursorMap, he, eq, acknowledge, encodeReply]
        rcases reply with out | reply
        · cases out <;> rfl
        · rfl
  | schedule word =>
    cases h : M.networkQuery.decode word with
    | none => simp [sideStep, withRoute, h, acknowledge, cursorMap]
    | some q =>
      cases eq : route s.endpoint (.network q) with
      | mk reply state =>
        have he := aligned s.endpoint (.network q)
        rw [eq] at he
        simp [sideStep, withRoute, h, call, cursorMap, he, eq, acknowledge, encodeReply]
        rcases reply with out | reply
        · cases out <;> rfl
        · rfl
  | program word =>
    cases h : M.writes.bind (fun codec => codec.decode word) with
    | none => simp [sideStep, withRoute, h, acknowledge, cursorMap]
    | some entry => cases entry; simp [sideStep, withRoute, h, acknowledge, cursorMap]

variable (Z A : Controller O) {R : Type} [Fintype R]

include aligned in
/-- Lifting endpoint state agreement through arbitrary native quantum activations,
including programs that continue after delivery or a closed network. -/
theorem accept_map (pub : Word) (s : Cursor O n U) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M pub (cursorMap f s) v = accept Z A (withRoute M route) pub s v := by
  refine accept.induct Z A (withRoute M route) pub
    (fun s v => accept Z A M pub (cursorMap f s) v = accept Z A (withRoute M route) pub s v)
    ?_ ?_ ?_ ?_ s v
  · intro s v owner left
    rw [accept_environment Z A M _ _ _ owner, accept_environment Z A (withRoute M route) _ _ _ owner]
    simp [cursorMap, left]
  · intro s v owner left x ih
    rw [accept_environment Z A M _ _ _ owner, accept_environment Z A (withRoute M route) _ _ _ owner]
    have left' : (cursorMap f s).envLeft ≠ 0 := left
    simp only [left, left', ↓reduceIte]
    apply Finset.sum_congr rfl
    intro o _
    change Z.Outcome n x at o
    rw [envStep_map M route f aligned]
    let p := envStep (withRoute M route) s (EnvAction.decode (List.ofFn o))
    let z := envBranch Z A x s.table o v
    change (match progressMap f p with
      | .done b => if b then ‖z‖ ^ 2 else 0
      | .resume t => accept Z A M pub t z) =
        (match p with
        | .done b => if b then ‖z‖ ^ 2 else 0
        | .resume t => accept Z A (withRoute M route) pub t z)
    cases h : p with
    | done b => rfl
    | resume t => exact ih o t h
  · intro s v owner left ih
    rw [accept_side Z A M _ _ _ owner, accept_side Z A (withRoute M route) _ _ _ owner]
    have left' : (cursorMap f s).sideLeft = 0 := left
    simp only [left, left', ↓reduceIte]
    rw [left] at ih
    exact ih
  · intro s v owner left x ih
    rw [accept_side Z A M _ _ _ owner, accept_side Z A (withRoute M route) _ _ _ owner]
    have left' : (cursorMap f s).sideLeft ≠ 0 := left
    simp only [left, left', ↓reduceIte]
    apply Finset.sum_congr rfl
    intro o _
    rw [sideStep_map M route f aligned]
    exact ih o

variable (left right : Route (U := U) M)

/-- A private invariant can restrict state agreement. Both routed implementations
must agree at every state satisfying the invariant and preserve it there. -/
theorem accept_eq_on (live : U → Prop)
    (agrees : ∀ s q, live s → left s q = right s q)
    (keeps : ∀ s q, live s → live (left s q).2)
    (pub : Word) (s : Cursor O n U) (ok : live s.endpoint)
    (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A (withRoute M left) pub s v = accept Z A (withRoute M right) pub s v := by
  let subRoute : Route (U := Subtype live) M := fun t q =>
    ((left t.val q).1, ⟨(left t.val q).2, keeps t.val q t.property⟩)
  let t : Cursor O n (Subtype live) :=
    { endpoint := ⟨s.endpoint,ok⟩
      table := s.table
      next := s.next
      mail := s.mail
      envLeft := s.envLeft
      sideLeft := s.sideLeft }
  have hleft : ∀ t q, left t.val q = Prod.map id Subtype.val (subRoute t q) := fun _ _ => rfl
  have hright : ∀ t q, right t.val q = Prod.map id Subtype.val (subRoute t q) := fun t q =>
    (agrees t.val q t.property).symm.trans (hleft t q)
  have L := accept_map (withRoute M left) subRoute Subtype.val hleft Z A pub t v
  have R := accept_map (withRoute M right) subRoute Subtype.val hright Z A pub t v
  exact L.trans R.symm

end EchoOT.HonestSimulation
