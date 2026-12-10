module

public import EchoOT.NativeImplementationReceiverPost
public import EchoOT.NativeReceiverEvent
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverEvent
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeImplementationReceiverSchedule
import all EchoOT.NativeReplay

/-! The split receiver preserves its measured choice through the entire
timing window before the honest offer. Closing the window resumes both
native actors with their original retained state. -/

public section
set_option maxRecDepth 4096
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine ReceiverAfterChallenge NativeReplay NativeReplayScheduler HonestSimulation
open NativeCutMap
open scoped BigOperators Classical

section Choice

variable {K : Type} (P : Real.Primitives K) (keys : Real.Branches K) (b : Bool)

abbrev LateCoupled := {x : Coupled P keys //
  NativeReceiverSegments.allowed .offer x.1.1.phase ∧ x.1.2.2.choice = some b}

abbrev LateCoupled.shadow (x : LateCoupled P keys b) := x.1.1.1
abbrev LateCoupled.role (x : LateCoupled P keys b) := x.1.1.2

theorem pending_choice (x : LateCoupled P keys b) (phase : x.1.1.1.phase = .late) :
    x.1.1.2.1.phase = .pending keys b := by
  have rel := x.1.2.2
  unfold SamePhase at rel
  rw [phase] at rel
  obtain ⟨j,pending,ideal⟩ := rel
  have choice := x.2.2
  change x.1.1.2.2.choice = some b at choice
  rw [ideal] at choice
  change some j = some b at choice
  simpa only [Option.some.inj choice] using pending

variable {QA V SC : Type} [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq QA]
  (S : ProofInterface.Scheme QA V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC) (ρ : ReceiverMachine.Tape P SC) (z : P.Message)
  (G : ProofInterface.Tables K QA V)

noncomputable def lateRoute (x : LateCoupled P keys b) (cmd : SessionCommand P) :
    SessionReply P × LateCoupled P keys b :=
  let next := coupledRoute P ρ z S G keys x.1 cmd
  (next.1,⟨next.2,by
    by_cases h : cut x.1.1.1 cmd = none
    · simpa only [next,coupledRoute,dite_eq_left h] using And.intro
        (NativeReceiverSegments.route_phase .offer x.1.1.1 cmd x.2.1)
        ((offer_choice_preserved P S ρ z G keys x.1.1.1 x.1.1.2 x.2.1 x.1.2 cmd).trans x.2.2)
    · simpa only [next,coupledRoute,dite_eq_right h] using x.2⟩)

end Choice

theorem score_equal_on {W X : Type} [Fintype W] (t : Tree W X) (p : X → Prop)
    (f g : X → EuclideanSpace ℂ W → ℝ) (valid : t.every p)
    (agree : ∀ x, p x → ∀ v, f x v = g x v) (v : EuclideanSpace ℂ W) : t.score f v = t.score g v := by
  induction t generalizing v with
  | leaf b => exact agree b valid v
  | observe c emit next ih =>
    simp only [Tree.score]
    exact Finset.sum_congr rfl fun o _ => ih o (valid o) _

section Native

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Base" => I.primitives i pub
local instance : AddCommGroup (I.K i) := I.group i
local instance : DecidableEq (I.K i) := I.eqKey i
local instance : DecidableEq (Base).Challenge := I.eqChallenge i pub
variable {QA V SC : Type} [DecidableEq QA]
  (S : ProofInterface.Scheme QA V (ProofInterface.Statement (I.primitives i pub))
    (ProofInterface.Witness (I.primitives i pub)) (I.primitives i pub).Proof
    (I.primitives i pub).ProofCoins SC)
  (ρ : ReceiverMachine.Tape (I.primitives i pub) SC) (z : (I.primitives i pub).Message)
  (G : ProofInterface.Tables (I.K i) QA V)
variable (keys : Real.Branches (I.K i)) (bit : Bool)
variable (Z A : Controller O) {R : Type} [Fintype R]

local notation "M" => endpoint I i pub
local notation "N" => withRoute M (postRoute Base ρ z S G)
local notation "word" => I.publicWord i {1} pub
local notation "Both" => LateCoupled Base keys bit
local notation "left" => LateCoupled.shadow Base keys bit
local notation "right" => LateCoupled.role Base keys bit
local notation "r" => lateRoute Base keys bit S ρ z G
local notation "stop" => (fun (s : Cursor O i Both) q => shadowStop I i pub (cursorMap left s) q)

/-- A fixed-tape split replay consumes a valid late offer on its measured
request. The other leaves are environment decisions or clock exhaustion. -/
noncomputable def lateRead : Leaf O i (Short I i pub) → World Z A (R := R) i → ℝ
  | .pending s q, ψ =>
    match NativeReceiverSegments.event I i pub (.pending (Snapshot.capture s) q) with
    | some (.late m) => accept Z A M word ((NativeReceiverSegments.applyNotice I i pub
      (Snapshot.capture s) q (.send (splitCipher Base ρ z keys bit m))).restore s.table) ψ
    | _ => 0
  | .output b, ψ => if b then ‖ψ‖ ^ 2 else 0
  | .exhausted, _ => 0

private theorem later_request (s : Cursor O i Both) (q : NativeReplay.Request) (h : stop s q = true) :
    ∃ w a b, q = .environment (.party 0 w) ∧
      (I.partyInput i pub).decode w = some (.offer a b) ∧
      (left s.endpoint).phase = .late := by
  have phase := s.endpoint.2.1
  change NativeReceiverSegments.allowed .offer (left s.endpoint).phase at phase
  change ((decoded M q).bind (cut (left s.endpoint))).isSome = true at h
  cases q with
  | environment act =>
    cases act with
    | party j w =>
      cases e : (I.partyInput i pub).decode w with
      | none => simp [decoded,endpoint,e] at h
      | some cmd =>
        fin_cases j <;> cases cmd <;> cases ph : (left s.endpoint).phase <;>
          simp [decoded,endpoint,e,cut,ph] at h
        exact ⟨w,_,_,rfl,e,rfl⟩
    | _ => contradiction
  | side act =>
    cases act with
    | party j w => cases e : (I.partyInput i pub).decode w <;> simp [decoded,endpoint,e,cut] at h
    | schedule w =>
      cases e : (I.realQuery i pub).decode w with
      | none => simp [decoded,endpoint,e] at h
      | some cmd =>
        cases cmd with
        | deliverToSender =>
          cases ph : (left s.endpoint).phase with
          | echo offer => simp [NativeReceiverSegments.allowed,ph] at phase
          | _ => simp [decoded,endpoint,e,cut,ph] at h
        | _ => simp [decoded,endpoint,e,cut] at h
    | _ => contradiction

include S ρ z G in
theorem late_scheduled_score (s : Cursor O i Both) (fuel : ℕ) (enough : s.rank < fuel)
    (v : World Z A (R := R) i) :
    (NativeReplay.run Z A M word (shadowStop I i pub) fuel (cursorMap left s)).score
        (lateRead I i pub ρ z keys bit Z A) v = accept Z A N word (cursorMap right s) v := by
  let t := NativeReplay.run (R := R) Z A (withRoute M r) word stop fuel s
  have no_cut (x : Cursor O i Both) (q : NativeReplay.Request) (before : stop x q = false)
      (cmd : SessionCommand Base) (eq : decoded M q = some cmd) : cut (left x.endpoint) cmd = none := by
    change ((decoded M q).bind (cut (left x.endpoint))).isSome = false at before
    rw [eq] at before
    change (cut (left x.endpoint) cmd).isSome = false at before
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp before)
  have routeShadow := NativeCutMap.run_map M r left Z A (R := R) word (shadowStop I i pub) stop
    (fun _ _ => rfl) (fun x q h cmd e => coupled_replay Base ρ z S G keys x.endpoint.1 cmd
      (no_cut x q h cmd e)) fuel s
  have routeRole := NativeCutMap.run_map N r right Z A (R := R) word (programStop I i pub) stop
    (fun x q => programStop_eq I i pub keys (cursorMap Subtype.val x) q)
    (fun x q h cmd e => coupled_role Base ρ z S G keys x.endpoint.1 cmd (no_cut x q h cmd e)) fuel s
  rw [← run_native Z A N word (programStop I i pub) fuel (cursorMap right s) v enough,
    routeShadow,routeRole,score_map,score_map]
  apply score_equal_on t (Leaf.validCut stop) _ _
    (runWith_valid Z A (withRoute M r) word (nativeEmitters Z A) stop fuel s) _ v
  intro leaf valid ψ
  cases leaf with
  | output b => rfl
  | exhausted => rfl
  | pending x q =>
    obtain ⟨w,a,b,rfl,decoded,phase⟩ := later_request I i pub keys bit x q valid.1
    have pend := pending_choice Base keys bit x.endpoint phase
    have same := late_native_score I i pub S ρ z G Z A keys (cursorMap Subtype.val x) w a b bit decoded phase pend ψ
    have event : NativeReceiverSegments.event I i pub (.pending (Snapshot.capture (cursorMap left x))
        (.environment (.party 0 w))) = some (.late (fun j => Ideal.select a b j)) := by
      simp only [NativeReceiverSegments.event,NativeCutMap.decoded,endpoint,decoded,Option.map_some]
      change cut (left x.endpoint) (.honestParty 0 (.offer a b)) = _
      simp [cut,phase]
    simp only [NativeCutMap.leafMap,lateRead,event]
    exact same.symm

end Native
end EchoOT.NativeImplementation.Receiver
