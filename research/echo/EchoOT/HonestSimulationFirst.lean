module

public import EchoOT.HonestSimulationCuts
import all EchoOT.NativeReplay
import all EchoOT.LocalUC
import all EchoOT.Execution

/-!
# The first receiver choice in the honest replay

The native choice cut precedes the first flight. All earlier commands,
including offers and network polling, have the same behavior for every
address tape.
-/

public section

namespace EchoOT.HonestSimulation

open LocalUC NativeReplay Finset
open scoped BigOperators

section First

variable {O : Oracle} (I : Instance O) (n : ℕ) (pub : I.Public n) (H : O.Table n)

abbrev ContextState := Replay (PrimitivesAt I n pub H).Message
abbrev ContextCursor := Cursor O n (ContextState I n pub H)

@[expose] def firstAt (s : ContextCursor I n pub H) : Request → Option Bool
  | .environment (.party i w) =>
    if i = 1 ∧ s.endpoint.choice.isNone then
      match (I.partyInput n pub).decode w with
      | some (.choose b) => some b
      | _ => none
    else none
  | _ => none

@[expose] def stopChoice (s : ContextCursor I n pub H) (q : Request) : Bool :=
  (firstAt I n pub H s q).isSome

@[expose] def packetEndpoint (tape : ContextState I n pub H → Packets (PrimitivesAt I n pub H)) :
    Endpoint O n (ContextState I n pub H) := withRoute (I.real n ∅ pub H) (replayAt I n pub H tape)

variable (left right : ContextState I n pub H → Packets (PrimitivesAt I n pub H))

include left right in
theorem choice_route_agree (s : ContextState I n pub H) (waiting : s.choice = none)
    (q : Execution.Command (Ideal.Input (I.primitives n pub).Message) (Network.Query (I.primitives n pub))) :
    (packetEndpoint I n pub H left).route s q = (packetEndpoint I n pub H right).route s q := by
  cases q with
  | honestParty _ _ | corruptParty _ _ => rfl
  | network q =>
    let q' := (I.routines n pub).realQuery H q
    change Prod.map _ id (Prod.map Execution.Reply.network id (s.wire (left s) q')) =
      Prod.map _ id (Prod.map Execution.Reply.network id (s.wire (right s) q'))
    have h : s.wire (left s) q' = s.wire (right s) q' := by
      clear_value q'
      cases s <;> try cases waiting
      cases q' with
      | readSender i | readReceiver i => rcases i with _ | _ | _ <;> rfl
      | deliverToSender | deliverToReceiver | injectSender _ | injectReceiver _ => rfl
    rw [h]

theorem Replay.choice_party {M : Type} (s : Replay M) (i : Fin 2) (x : Ideal.Input M) :
    (s.party i x).2.choice = if i = 1 then
      match x with
      | .choose b => s.choice.orElse fun _ => some b
      | _ => s.choice
      else s.choice := by
  rcases s with m | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,l,r,polled⟩
  all_goals first | (rcases m with _ | ⟨l,r⟩) | cases polled
  all_goals fin_cases i <;> cases x <;> rfl

theorem Replay.choice_deliver {K : Type} {P : Real.Primitives K}
    (s : Replay P.Message) (q : Network.Query P) :
    (s.deliver q).choice = s.choice := by
  cases q <;> cases s <;> try rfl
  rename_i _ m
  rcases m with _ | ⟨l,r⟩ <;> rfl

include left in
theorem choice_route_chosen (s : ContextState I n pub H)
    (q : Execution.Command (Ideal.Input (I.primitives n pub).Message) (Network.Query (I.primitives n pub))) :
    ((packetEndpoint I n pub H left).route s q).2.choice =
      match q with
      | .honestParty i (.choose b) => if i = 1 then s.choice.orElse fun _ => some b else s.choice
      | _ => s.choice := by
  cases q with
  | honestParty i x =>
    change (s.party i x).2.choice = _
    have h := s.choice_party i x
    cases x <;> simpa only [ite_self] using h
  | corruptParty _ _ => rfl
  | network q =>
    change (s.deliver ((I.routines n pub).realQuery H q)).choice = s.choice
    exact s.choice_deliver _

include left right in
theorem request_eq_at (s : ContextCursor I n pub H) (q : Request)
    (eq : ∀ cmd, (packetEndpoint I n pub H left).route s.endpoint cmd =
      (packetEndpoint I n pub H right).route s.endpoint cmd) :
    q.route (packetEndpoint I n pub H left) s = q.route (packetEndpoint I n pub H right) s := by
  let E := packetEndpoint I n pub H left
  let F := packetEndpoint I n pub H right
  have callEq (q : Execution.Command (Ideal.Input (I.primitives n pub).Message)
      (Network.Query (I.primitives n pub))) (s₁ : ContextCursor I n pub H)
      (same : s₁.endpoint = s.endpoint) : call E s₁ q = call F s₁ q := by
    have sameRoute : E.route s₁.endpoint q = F.route s₁.endpoint q := by rw [same]; exact eq q
    unfold call
    rw [sameRoute]
    rcases F.route s₁.endpoint q with ⟨reply,next⟩
    rcases reply with out | reply
    · cases out <;> rfl
    · rfl
  cases q with
  | environment action =>
    cases action with
    | send _ | output _ | invalid => rfl
    | party i word =>
      change Progress.resume (routeWord E {s with envLeft := s.envLeft - 1} (.honestParty i) word) =
        Progress.resume (routeWord F {s with envLeft := s.envLeft - 1} (.honestParty i) word)
      cases h : E.partyInput.decode word with
      | none =>
        have h' : F.partyInput.decode word = none := h
        simp only [routeWord, h, h']
      | some x =>
        have h' : F.partyInput.decode word = some x := h
        simp only [routeWord, h, h', Progress.resume.injEq]
        exact callEq (.honestParty i x) _ rfl
  | side action =>
    cases action with
    | send _ | halt | invalid | program _ => rfl
    | party i word =>
      change Progress.resume (routeWord E {s with sideLeft := s.sideLeft - 1} (.corruptParty i) word) =
        Progress.resume (routeWord F {s with sideLeft := s.sideLeft - 1} (.corruptParty i) word)
      cases h : E.partyInput.decode word with
      | none =>
        have h' : F.partyInput.decode word = none := h
        simp only [routeWord, h, h']
      | some x =>
        have h' : F.partyInput.decode word = some x := h
        simp only [routeWord, h, h', Progress.resume.injEq]
        exact callEq (.corruptParty i x) _ rfl
    | schedule word =>
      change Progress.resume (sideStep E s (.schedule word)) = Progress.resume (sideStep F s (.schedule word))
      cases h : E.networkQuery.decode word with
      | none =>
        have h' : F.networkQuery.decode word = none := h
        simp only [sideStep, h, h']
      | some q =>
        have h' : F.networkQuery.decode word = some q := h
        simp only [sideStep, h, h', Progress.resume.injEq]
        exact callEq (.network q) _ rfl

include left in
theorem request_choice (s t : ContextCursor I n pub H) (q : Request)
    (resume : q.route (packetEndpoint I n pub H left) s = .resume t) :
    t.endpoint.choice = s.endpoint.choice.orElse (fun _ => firstAt I n pub H s q) := by
  let E := packetEndpoint I n pub H left
  have old : ∀ a : Option Bool, a.orElse (fun _ => none) = a := by intro a; cases a <;> rfl
  cases q with
  | environment action =>
    cases action with
    | output b => cases resume
    | send w | invalid => cases resume; simp [firstAt, acknowledge]
    | party i word =>
      change envStep E s (.party i word) = .resume t at resume
      cases h : (I.partyInput n pub).decode word with
      | none =>
        have h' : E.partyInput.decode word = none := h
        simp only [envStep, routeWord, h', Progress.resume.injEq] at resume
        subst t
        simp [acknowledge, firstAt, h]
      | some x =>
        have h' : E.partyInput.decode word = some x := h
        simp only [envStep, routeWord, h', Progress.resume.injEq] at resume
        subst t
        change (E.route s.endpoint (.honestParty i x)).2.choice = _
        have updated := choice_route_chosen I n pub H left s.endpoint (.honestParty i x)
        change (E.route s.endpoint (.honestParty i x)).2.choice = _ at updated
        rw [updated]
        by_cases hi : i = 1 <;> cases x <;> cases hm : s.endpoint.choice <;>
          simp [firstAt, h, hi, hm]
  | side action =>
    simp only [Request.route, Progress.resume.injEq] at resume
    subst t
    simp only [firstAt, old]
    cases action with
    | send _ | halt | invalid | program _ => rfl
    | party i word =>
      simp only [sideStep, routeWord]
      split
      · rfl
      · rename_i _ x _
        change (E.route s.endpoint (.corruptParty i x)).2.choice = s.endpoint.choice
        exact choice_route_chosen I n pub H left s.endpoint (.corruptParty i x)
    | schedule word =>
      simp only [sideStep]
      split
      · rfl
      · rename_i _ q _
        change (E.route s.endpoint (.network q)).2.choice = s.endpoint.choice
        exact choice_route_chosen I n pub H left s.endpoint (.network q)

variable (Z A : Controller O) {R : Type} [Fintype R]

include left right in
/-- The genuine native prefix through the measured first choice is independent
of the address, second-flight and payload tapes. -/
theorem compile_choice_eq (s : ContextCursor I n pub H) (waiting : s.endpoint.choice = none) :
    compile (R := R) Z A (packetEndpoint I n pub H left) (I.publicWord n ∅ pub) (stopChoice I n pub H) s =
      compile Z A (packetEndpoint I n pub H right) (I.publicWord n ∅ pub) (stopChoice I n pub H) s := by
  unfold compile
  refine run_congr_before Z A _ _ _ _ (fun t : ContextCursor I n pub H => t.endpoint.choice = none) ?_ ?_ _ s waiting
  · intro t q ht cut
    refine ⟨request_eq_at I n pub H left right t q (choice_route_agree I n pub H left right t.endpoint ht),
      fun u hu => ?_⟩
    have stopped : firstAt I n pub H t q = none := by
      unfold stopChoice at cut
      cases h : firstAt I n pub H t q <;> simp_all
    rw [request_choice I n pub H left t u q hu, ht, stopped]
    rfl
  · intro _ ht
    exact ht

theorem chosen_at_cut (s : ContextCursor I n pub H) (q : Request) (b : Bool)
    (chosen : firstAt I n pub H s q = some b) : s.endpoint.choice = none := by
  cases q with
  | side _ => cases chosen
  | environment act =>
    cases act with
    | send _ | output _ | invalid => cases chosen
    | party i word =>
      cases hm : s.endpoint.choice with
      | none => rfl
      | some _ => simp [firstAt, hm] at chosen

include left right in
theorem accept_choice_same (b : Bool) (s : ContextCursor I n pub H) (chosen : s.endpoint.choice = some b)
    (same : ∀ u, u.choice = some b → left u = right u) (v : World Z A (R := R) n) :
    accept Z A (packetEndpoint I n pub H left) (I.publicWord n ∅ pub) s v =
    accept Z A (packetEndpoint I n pub H right) (I.publicWord n ∅ pub) s v := by
  unfold packetEndpoint
  refine accept_eq_on (I.real n ∅ pub H) Z A _ _ (fun u => u.choice = some b) ?_ ?_ _ s chosen v
  · intro u q held
    have tapes := same u held
    unfold replayAt replayRoute Execution.route
    cases (I.routines n pub).command H q <;> simp [tapes]
  · intro u q held
    have kept := choice_route_chosen I n pub H left u q
    change ((packetEndpoint I n pub H left).route u q).2.choice = some b
    rw [kept]
    cases q with
    | honestParty i x => cases x <;> simp [held]
    | corruptParty _ _ | network _ => exact held

include left right in
theorem native_choice_same (s : ContextCursor I n pub H) (q : Request) (b : Bool)
    (chosen : firstAt I n pub H s q = some b) (same : ∀ u, u.choice = some b → left u = right u)
    (v : World Z A (R := R) n) :
    NativeReplay.native Z A (packetEndpoint I n pub H left) (I.publicWord n ∅ pub) (.pending s q) v =
    NativeReplay.native Z A (packetEndpoint I n pub H right) (I.publicWord n ∅ pub) (.pending s q) v := by
  have waiting := chosen_at_cut I n pub H s q b chosen
  have eq := request_eq_at I n pub H left right s q (choice_route_agree I n pub H left right s.endpoint waiting)
  simp only [NativeReplay.native, ← eq]
  cases next : q.route (packetEndpoint I n pub H left) s with
  | done b => rfl
  | resume t =>
    have bound := request_choice I n pub H left s t q next
    rw [waiting, chosen] at bound
    exact accept_choice_same I n pub H left right Z A b t bound same v

omit left right in
/-- In the uniform LWE case, choose the two labelled addresses independently
before the interaction. This equality holds for the actual native cursor
and each immutable oracle table, including paths that never choose. -/
theorem uniform_addresses_native [Fintype (I.K n)]
    (tape : Real.Branches (I.K n) → ContextState I n pub H → Packets (PrimitivesAt I n pub H))
    (dummy : Packets (PrimitivesAt I n pub H)) (s : ContextCursor I n pub H)
    (waiting : s.endpoint.choice = none) (v : World Z A (R := R) n) :
    let _ := I.group n
    let hash := (PrimitivesAt I n pub H).H
    (𝔼 p : I.K n, 𝔼 a : I.K n,
      accept Z A (packetEndpoint I n pub H
        (fun u => tape (addressesFrom hash (u.choice.getD false) p a) u))
        (I.publicWord n ∅ pub) s v) =
    𝔼 t : Real.Branches (I.K n), accept Z A (packetEndpoint I n pub H (tape t))
      (I.publicWord n ∅ pub) s v := by
  dsimp only
  let _ := I.group n
  let hash := (PrimitivesAt I n pub H).H
  let c := I.publicWord n ∅ pub
  let stop := stopChoice I n pub H
  let E := packetEndpoint I n pub H (fun _ => dummy)
  let tree := compile (R := R) Z A E c stop s
  let use (f : ContextState I n pub H → Packets (PrimitivesAt I n pub H)) :=
    NativeReplay.native (R := R) Z A (packetEndpoint I n pub H f) c
  let orientation (p a : I.K n) (u : ContextState I n pub H) :=
    tape (addressesFrom hash (u.choice.getD false) p a) u
  have fills (f : ContextState I n pub H → Packets (PrimitivesAt I n pub H)) :
      accept Z A (packetEndpoint I n pub H f) c s v = tree.score (use f) v := by
    rw [← compile_native Z A (packetEndpoint I n pub H f) c stop s v]
    unfold tree E use
    rw [compile_choice_eq I n pub H f (fun _ => dummy) Z A s waiting]
  change (𝔼 p : I.K n, 𝔼 a : I.K n, accept Z A (packetEndpoint I n pub H (orientation p a)) c s v) =
    𝔼 t : Real.Branches (I.K n), accept Z A (packetEndpoint I n pub H (tape t)) c s v
  simp_rw [fills, Tree.score_sum, expect_sum_comm]
  apply sum_congr rfl
  intro h _
  have valid := tree.every_result (compile_valid Z A E c stop s) h
  generalize leaf : tree.result h = cut at valid ⊢
  cases cut with
  | output b => simp [use, NativeReplay.native]
  | exhausted => simp [use, NativeReplay.native]
  | pending u q =>
    obtain ⟨found, _⟩ := valid
    change (firstAt I n pub H u q).isSome = true at found
    obtain ⟨b, bound⟩ := Option.isSome_iff_exists.mp found
    let run (t : Real.Branches (I.K n)) :=
      use (tape t) (.pending u q) (tree.residualMap h v)
    calc
      _ = 𝔼 p : I.K n, 𝔼 a : I.K n, run (addressesFrom hash b p a) := by
        apply expect_congr rfl
        intro p _
        apply expect_congr rfl
        intro a _
        exact native_choice_same I n pub H (orientation p a) (tape (addressesFrom hash b p a))
          Z A u q b bound (by intro u chosen; simp [orientation, chosen]) _
      _ = _ := uniform_addresses hash b run

end First

end EchoOT.HonestSimulation
