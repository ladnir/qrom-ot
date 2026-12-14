module

public import EchoOT.HonestSimulationNative
public import EchoOT.HonestSimulationCrypto
public import EchoOT.NativeReplayReadout
import all EchoOT.NativeReplay
import all EchoOT.LocalUC
import all EchoOT.Execution

/-!
# Measured cuts for honest transcript replacements

A private tape can be changed across a measured cut if routing before the
cut preserves the same cursor. The proof charges the continuation against
the Born mass of each retained branch.
-/

public section

namespace EchoOT.HonestSimulation

open LocalUC NativeReplay Cslib.Probability.PMF
open scoped BigOperators

section ReplayCut

variable {O : Oracle} {n : ℕ} {T R : Type} [Fintype R]
variable (Z A : Controller O) (M N : Endpoint O n T) (pub : Word)

theorem run_congr_before
    (stop : Cursor O n T → Request → Bool) (safe : Cursor O n T → Prop)
    (dispatch : ∀ s q, safe s → stop s q = false →
      q.route M s = q.route N s ∧ ∀ t, q.route M s = .resume t → safe t)
    (timeout : ∀ s, safe s → safe {s with next := .environment, mail := .inactive})
    (fuel : ℕ) (s : Cursor O n T) (ok : safe s) :
    run Z A M (R := R) pub stop fuel s = run Z A N pub stop fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have node (q : Request) :
        routeNode M stop s q (run Z A M (R := R) pub stop fuel) =
          routeNode N stop s q (run Z A N pub stop fuel) := by
      by_cases cut : stop s q
      · simp only [routeNode, cut, ↓reduceIte]
      · have hcut : stop s q = false := Bool.eq_false_iff.mpr cut
        obtain ⟨eq, safeNext⟩ := dispatch s q ok hcut
        simp only [routeNode, cut, ← eq]
        cases h : q.route M s with
        | done _ => rfl
        | resume t => exact ih t (safeNext t h)
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp only [runWith, owner, clock, ↓reduceIte]
      · simp only [runWith, owner, clock, ↓reduceIte]
        congr 1
        funext o
        exact node _
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [runWith, owner, clock, ↓reduceIte]
        have safeNext := timeout s ok
        rw [clock] at safeNext
        exact ih _ safeNext
      · simp only [runWith, owner, clock, ↓reduceIte]
        congr 1
        funext o
        exact node _

end ReplayCut

section Weighted

open Finset ProofInterface
open Cslib.Probability (CloseTo)
open scoped NNReal
variable {W B X : Type} [Fintype W] [Fintype X]

theorem average_tree (tree : Tree W B) (d : PMF X)
    (fill : X → B → EuclideanSpace ℂ W → ℝ) (v : EuclideanSpace ℂ W) :
    average d (fun coin => tree.score (fill coin) v) =
      tree.score (fun leaf ψ => average d (fun coin => fill coin leaf ψ)) v := by
  simp only [Tree.score_sum, AdaptiveProof.average_sum]

private theorem average_branch_close {d₀ d₁ : PMF X} (ε : ℝ≥0) (tv : CloseTo d₀ d₁ ε)
    (f : X → ℝ) (mass : ℝ) (positive : 0 ≤ mass) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ mass) :
    |average d₀ f - average d₁ f| ≤ ε * mass := by
  rcases eq_or_lt_of_le positive with rfl | pos
  · have zero : f = fun _ => 0 := funext fun x => le_antisymm (bounds x).2 (bounds x).1
    simp [zero, average_const]
  · have bound := average_close tv (fun x => f x / mass)
      (fun x => div_nonneg (bounds x).1 positive)
      (fun x => (div_le_iff₀ pos).mpr (by simpa using (bounds x).2))
    have div (draw : PMF X) : average draw (fun x => f x / mass) = average draw f / mass := by
      simp only [ProofInterface.average, mul_div_assoc, sum_div]
    rwa [div, div, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos] at bound

/-- The law at each leaf may use the measured honest offer and current
keys. The experiment pays a single law replacement on the live residual. -/
theorem measured_payload_gap (tree : Tree W B)
    (real ideal : B → PMF X) (loss : B → ℝ≥0)
    (read : B → X → EuclideanSpace ℂ W → ℝ) (v : EuclideanSpace ℂ W)
    (close : ∀ h : tree.History, CloseTo (real (tree.result h)) (ideal (tree.result h)) (loss (tree.result h)))
    (bound : ∀ h x ψ, 0 ≤ read (tree.result h) x ψ ∧ read (tree.result h) x ψ ≤ ‖ψ‖ ^ 2) :
    |tree.score (fun b ψ => average (real b) (fun x => read b x ψ)) v -
      tree.score (fun b ψ => average (ideal b) (fun x => read b x ψ)) v| ≤
        ∑ h : tree.History, (loss (tree.result h) : ℝ) * ‖tree.residualMap h v‖ ^ 2 := by
  refine Tree.score_gap tree
    (fun b ψ => average (real b) (fun x => read b x ψ))
    (fun b ψ => average (ideal b) (fun x => read b x ψ))
    (fun b => (loss b : ℝ)) v ?_
  intro h ψ
  exact average_branch_close (loss (tree.result h)) (close h) _ _ (sq_nonneg _) (fun x => bound h x ψ)

end Weighted

section OfferCut

variable {K : Type} {P : Real.Primitives K}

@[expose] def Packets.withPayload (p : Packets P) (ct : Real.Branches P.MessageCipher) : Packets P :=
  {p with payloads := ct}

theorem Replay.offer_deliver (s : Replay P.Message) (q : Network.Query P) :
    (s.deliver q).offer = s.offer := by
  cases q <;> cases s <;> try rfl
  rename_i _ m
  rcases m with _ | ⟨l,r⟩ <;> rfl

theorem Replay.offer_party (s : Replay P.Message) (i : Fin 2) (x : Ideal.Input P.Message) :
    (s.party i x).2.offer = if i = 0 then
      match x with
      | .offer l r => s.offer.orElse fun _ => some (l,r)
      | _ => s.offer
      else s.offer := by
  rcases s with m | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,m⟩ | ⟨b,l,r,polled⟩
  all_goals first | (rcases m with _ | ⟨l,r⟩) | cases polled
  all_goals fin_cases i <;> cases x <;> rfl

theorem Replay.wire_noPayload (s : Replay P.Message) (none : s.offer = none)
    (p : Packets P) (x y : Real.Branches P.MessageCipher) (q : Network.Query P) :
    s.wire (p.withPayload x) q = s.wire (p.withPayload y) q := by
  have hread : ready (Ideal.readiness s.ideal) = false := by
    simp only [Replay.ideal, none, offered, Ideal.readiness, ready]
    cases s.choice <;> rfl
  cases q with
  | readSender i =>
    rcases i with _ | _ | i <;> simp [Replay.wire, wireStep, Packets.withPayload, hread]
  | readReceiver _ | deliverToSender | deliverToReceiver | injectSender _ | injectReceiver _ =>
    cases s <;> rfl

variable {O : Oracle} (I : Instance O) (n : ℕ) (pub : I.Public n) (H : O.Table n)


@[expose] def offerAt (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) : Request → Option ((PrimitivesAt I n pub H).Message × (PrimitivesAt I n pub H).Message)
  | .environment (.party i word) =>
    if i = 0 ∧ s.endpoint.offer.isNone then
      match (I.partyInput n pub).decode word with
      | some (.offer l r) => some (l,r)
      | _ => none
    else none
  | _ => none

@[expose] def stopOffer (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (q : Request) : Bool := (offerAt I n pub H s q).isSome

@[expose] def payloadEndpoint (p : Packets (PrimitivesAt I n pub H))
    (c : OfferPair (PrimitivesAt I n pub H).Message → Real.Branches (PrimitivesAt I n pub H).MessageCipher) : Endpoint O n (Replay (PrimitivesAt I n pub H).Message) :=
  withRoute (I.real n ∅ pub H) (replayAt I n pub H fun s => p.withPayload (c s.offer))

variable (p : Packets (PrimitivesAt I n pub H)) (c d : OfferPair (PrimitivesAt I n pub H).Message → Real.Branches (PrimitivesAt I n pub H).MessageCipher)

include p c d in
theorem payload_route_noPayload (s : Replay (PrimitivesAt I n pub H).Message) (noOffer : s.offer = none)
    (q : Execution.Command (Ideal.Input (I.primitives n pub).Message) (Network.Query (I.primitives n pub))) :
    (payloadEndpoint I n pub H p c).route s q = (payloadEndpoint I n pub H p d).route s q := by
  cases q with
  | honestParty _ _ | corruptParty _ _ => rfl
  | network q =>
    let q' := (I.routines n pub).realQuery H q
    change Prod.map _ id (Prod.map Execution.Reply.network id (s.wire (p.withPayload (c s.offer)) q')) =
      Prod.map _ id (Prod.map Execution.Reply.network id (s.wire (p.withPayload (d s.offer)) q'))
    rw [s.wire_noPayload noOffer]

include p c in
theorem payload_bound_offer (s : Replay (PrimitivesAt I n pub H).Message)
    (q : Execution.Command (Ideal.Input (I.primitives n pub).Message) (Network.Query (I.primitives n pub))) :
    ((payloadEndpoint I n pub H p c).route s q).2.offer =
      match q with
      | .honestParty i (.offer l r) =>
        if i = 0 then s.offer.orElse fun _ => some (l,r) else s.offer
      | _ => s.offer := by
  cases q with
  | honestParty i x =>
    change (s.party i x).2.offer = _
    have h := Replay.offer_party (P := PrimitivesAt I n pub H) s i x
    cases x <;> simpa only [ite_self] using h
  | corruptParty i x => rfl
  | network q =>
    change (s.deliver ((I.routines n pub).realQuery H q)).offer = s.offer
    exact s.offer_deliver _

include p c d in
theorem payload_request_eq (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (noOffer : s.endpoint.offer = none) (q : Request) :
    q.route (payloadEndpoint I n pub H p c) s = q.route (payloadEndpoint I n pub H p d) s := by
  let E := payloadEndpoint I n pub H p c
  let F := payloadEndpoint I n pub H p d
  have callEq (q : Execution.Command (Ideal.Input (I.primitives n pub).Message)
      (Network.Query (I.primitives n pub))) (s₁ : Cursor O n (Replay (PrimitivesAt I n pub H).Message))
      (same : s₁.endpoint = s.endpoint) : call E s₁ q = call F s₁ q := by
    have eq : E.route s₁.endpoint q = F.route s₁.endpoint q := by
      rw [same]
      exact payload_route_noPayload I n pub H p c d _ noOffer q
    unfold call
    rw [eq]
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

include p c in
theorem payload_request_offer (s t : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (q : Request)
    (resume : q.route (payloadEndpoint I n pub H p c) s = .resume t) :
    t.endpoint.offer = s.endpoint.offer.orElse (fun _ => offerAt I n pub H s q) := by
  let E := payloadEndpoint I n pub H p c
  have old : ∀ a : Option ((PrimitivesAt I n pub H).Message × (PrimitivesAt I n pub H).Message), a.orElse (fun _ => none) = a := by
    intro a; cases a <;> rfl
  cases q with
  | environment action =>
    cases action with
    | output b => cases resume
    | send w | invalid =>
      cases resume
      simp [offerAt, acknowledge]
    | party i word =>
      change envStep E s (.party i word) = .resume t at resume
      cases h : (I.partyInput n pub).decode word with
      | none =>
        have h' : E.partyInput.decode word = none := h
        simp only [envStep, routeWord, h', Progress.resume.injEq] at resume
        subst t
        simp [acknowledge, offerAt, h]
      | some x =>
        have h' : E.partyInput.decode word = some x := h
        simp only [envStep, routeWord, h', Progress.resume.injEq] at resume
        subst t
        change (E.route s.endpoint (.honestParty i x)).2.offer = _
        have updated := payload_bound_offer I n pub H p c s.endpoint (.honestParty i x)
        change (E.route s.endpoint (.honestParty i x)).2.offer = _ at updated
        rw [updated]
        by_cases hi : i = 0 <;> cases x <;> cases hm : s.endpoint.offer <;>
          simp [offerAt, h, hi, hm]
  | side action =>
    simp only [Request.route, Progress.resume.injEq] at resume
    subst t
    simp only [offerAt, old]
    cases action with
    | send _ | halt | invalid => rfl
    | program word => rfl
    | party i word =>
      simp only [sideStep, routeWord]
      split
      · rfl
      · rename_i _ x _
        change (E.route s.endpoint (.corruptParty i x)).2.offer = s.endpoint.offer
        exact payload_bound_offer I n pub H p c s.endpoint (.corruptParty i x)
    | schedule word =>
      simp only [sideStep]
      split
      · rfl
      · rename_i _ q _
        change (E.route s.endpoint (.network q)).2.offer = s.endpoint.offer
        exact payload_bound_offer I n pub H p c s.endpoint (.network q)

section Native

variable (Z A : Controller O) {R : Type} [Fintype R]

include p c d in
/-- The prefix of the adaptive first accepted offer is identical for every
payload sampler. This holds when the first offer precedes or follows the echo. -/
theorem compile_payload_eq (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (noOffer : s.endpoint.offer = none) :
    compile (R := R) Z A (payloadEndpoint I n pub H p c) (I.publicWord n ∅ pub) (stopOffer I n pub H) s =
      compile Z A (payloadEndpoint I n pub H p d) (I.publicWord n ∅ pub) (stopOffer I n pub H) s := by
  unfold compile
  refine run_congr_before Z A _ _ _ _ (fun s => s.endpoint.offer = none) ?_ ?_ _ s noOffer
  · intro s q hs cut
    refine ⟨payload_request_eq I n pub H p c d s hs q, fun t ht => ?_⟩
    have stopped : offerAt I n pub H s q = none := by
      unfold stopOffer at cut
      cases h : offerAt I n pub H s q <;> simp_all
    rw [payload_request_offer I n pub H p c s t q ht, hs, stopped]
    rfl
  · intro s hs
    exact hs

include p c in
theorem accept_payload_fixed (m : (PrimitivesAt I n pub H).Message × (PrimitivesAt I n pub H).Message)
    (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (bound : s.endpoint.offer = some m) (ψ : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A (payloadEndpoint I n pub H p c) (I.publicWord n ∅ pub) s ψ =
    accept Z A (payloadEndpoint I n pub H p (fun _ => c (some m))) (I.publicWord n ∅ pub) s ψ := by
  unfold payloadEndpoint
  refine accept_eq_on (I.real n ∅ pub H) Z A _ _ (fun s => s.offer = some m) ?_ ?_ _ s bound ψ
  · intro s q state
    have tapes : p.withPayload (c s.offer) = p.withPayload (c (some m)) := by rw [state]
    unfold replayAt replayRoute Execution.route
    cases (I.routines n pub).command H q <;> simp [tapes]
  · intro s q state
    have kept := payload_bound_offer I n pub H p c s q
    change ((payloadEndpoint I n pub H p c).route s q).2.offer = some m
    rw [kept]
    cases q with
    | honestParty i x => cases x <;> simp [state]
    | corruptParty _ _ | network _ => exact state

theorem offered_at_cut (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (q : Request)
    (m : (PrimitivesAt I n pub H).Message × (PrimitivesAt I n pub H).Message)
    (offered : offerAt I n pub H s q = some m) : s.endpoint.offer = none := by
  cases q with
  | side _ => cases offered
  | environment act =>
    cases act with
    | send _ | output _ | invalid => cases offered
    | party i word =>
      cases hm : s.endpoint.offer with
      | none => rfl
      | some _ => simp [offerAt, hm] at offered

include p c in
theorem native_fixed_payload (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (q : Request)
    (m : (PrimitivesAt I n pub H).Message × (PrimitivesAt I n pub H).Message)
    (offered : offerAt I n pub H s q = some m) (ψ : EuclideanSpace ℂ (Joint Z A n R)) :
    NativeReplay.native Z A (payloadEndpoint I n pub H p c) (I.publicWord n ∅ pub) (.pending s q) ψ =
    NativeReplay.native Z A (payloadEndpoint I n pub H p (fun _ => c (some m)))
      (I.publicWord n ∅ pub) (.pending s q) ψ := by
  have noOffer := offered_at_cut I n pub H s q m offered
  have same := payload_request_eq I n pub H p c (fun _ => c (some m)) s noOffer q
  simp only [NativeReplay.native, ← same]
  cases next : q.route (payloadEndpoint I n pub H p c) s with
  | done b => rfl
  | resume t =>
    have bound := payload_request_offer I n pub H p c s t q next
    rw [noOffer, offered] at bound
    exact accept_payload_fixed I n pub H p c Z A m t bound ψ

end Native

end OfferCut

section NativeTV

open Cslib.Probability (CloseTo)
open ProofInterface (average average_const)
open scoped NNReal
variable {O : Oracle} (I : Instance O) (n : ℕ) (pub : I.Public n) (H : O.Table n)
variable (Z A : Controller O) {R X : Type} [Fintype R] [Fintype X]
variable [Fintype (PrimitivesAt I n pub H).MessageCipher]

/-- Replace the actual pair of payloads at the first adaptive offer. Native
activations and the oracle remain live on both sides of the measured cut. -/
theorem native_payload_gap
    (p : Packets (PrimitivesAt I n pub H)) (coins : PMF X)
    (encrypt : OfferPair (PrimitivesAt I n pub H).Message → X → Real.Branches (PrimitivesAt I n pub H).MessageCipher)
    (uniform : PMF (Real.Branches (PrimitivesAt I n pub H).MessageCipher))
    (ε : ℝ≥0) (close : ∀ m, CloseTo (coins.map (encrypt (some m))) uniform ε)
    (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message)) (noOffer : s.endpoint.offer = none)
    (ψ : EuclideanSpace ℂ (Joint Z A n R)) :
    |average coins (fun x => accept Z A (payloadEndpoint I n pub H p (fun m => encrypt m x))
      (I.publicWord n ∅ pub) s ψ) -
     average uniform (fun ct => accept Z A (payloadEndpoint I n pub H p (fun _ => ct))
      (I.publicWord n ∅ pub) s ψ)| ≤ (ε : ℝ) * ‖ψ‖ ^ 2 := by
  let P := PrimitivesAt I n pub H
  let E := payloadEndpoint I n pub H p (fun _ => p.payloads)
  let cut := stopOffer I n pub H
  let header := I.publicWord n ∅ pub
  let tree := compile (R := R) Z A E header cut s
  let read (b : Leaf O n (Replay P.Message)) (ct : Real.Branches P.MessageCipher)
      (v : EuclideanSpace ℂ (Joint Z A n R)) :=
    NativeReplay.native Z A (payloadEndpoint I n pub H p (fun _ => ct)) header b v
  let draw (b : Leaf O n (Replay P.Message)) : PMF (Real.Branches P.MessageCipher) :=
    match b with
    | .pending s q =>
      match offerAt I n pub H s q with
      | some m => coins.map (encrypt (some m))
      | none => uniform
    | _ => uniform
  have fills (e : OfferPair P.Message → Real.Branches P.MessageCipher) :
      accept Z A (payloadEndpoint I n pub H p e) header s ψ =
        tree.score (NativeReplay.native Z A (payloadEndpoint I n pub H p e) header) ψ := by
    rw [← compile_native Z A (payloadEndpoint I n pub H p e) header cut s ψ]
    unfold tree E
    rw [compile_payload_eq I n pub H p e (fun _ => p.payloads) Z A s noOffer]
  have actual : average coins (fun x => accept Z A (payloadEndpoint I n pub H p (fun m => encrypt m x)) header s ψ) =
      tree.score (fun b v => average (draw b) (fun ct => read b ct v)) ψ := by
    simp_rw [fills]
    rw [average_tree, tree.score_sum, tree.score_sum]
    apply Finset.sum_congr rfl
    intro h _
    have valid := tree.every_result (compile_valid Z A E header cut s) h
    generalize eq : tree.result h = b at valid ⊢
    cases b with
    | output val =>
      simp only [draw, read, NativeReplay.native, average_const]
    | exhausted =>
      simp only [draw, read, NativeReplay.native, average_const]
    | pending u q =>
      obtain ⟨found, _⟩ := valid
      change (offerAt I n pub H u q).isSome = true at found
      cases offer : offerAt I n pub H u q with
      | none => simp [offer] at found
      | some m =>
        simp only [draw, offer, AdaptiveProof.average_map, read]
        congr 1
        funext x
        exact native_fixed_payload I n pub H p (fun pair => encrypt pair x) Z A u q m offer _
  have ideal : average uniform (fun ct => accept Z A (payloadEndpoint I n pub H p (fun _ => ct)) header s ψ) =
      tree.score (fun b v => average uniform (fun ct => read b ct v)) ψ := by
    simp_rw [fills]
    exact average_tree tree uniform (fun ct b v => read b ct v) ψ
  change |ProofInterface.average coins _ - ProofInterface.average uniform _| ≤ _
  rw [actual, ideal]
  have reflε : CloseTo uniform uniform ε := (Cslib.Probability.CloseTo.refl uniform).mono bot_le
  have comparison := measured_payload_gap tree draw (fun _ => uniform) (fun _ => ε) read ψ
    (by intro h
        cases leaf : tree.result h with
        | output _ | exhausted => simpa only [leaf, draw] using reflε
        | pending s q =>
          cases o : offerAt I n pub H s q with
          | none => simpa only [leaf, draw, o] using reflε
          | some m => simpa only [leaf, draw, o] using close m)
    (by intro h x v
        unfold read NativeReplay.native
        split
        · split <;> simp
        · exact ⟨le_rfl,sq_nonneg _⟩
        · split
          · split <;> simp
          · exact accept_bounds Z A _ _ _ _)
  simpa only [← Finset.mul_sum, tree.residual_total] using comparison

end NativeTV

end EchoOT.HonestSimulation
