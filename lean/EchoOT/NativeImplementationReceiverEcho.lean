module

public import EchoOT.NativeImplementationReceiverOffer
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverRoundResume
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeImplementationReceiverSchedule
import all EchoOT.NativeImplementationReceiverReplay
import all EchoOT.NativeReplay

/-! A measured echo either fixes the choice for a later offer or closes
the session. All branches retain the existing native workspace. -/

public section
set_option maxRecDepth 4096
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine ReceiverAfterChallenge NativeReplay NativeReplayScheduler HonestSimulation
open NativeCutMap
open scoped Classical

section Echo
variable {K : Type} (P : Real.Primitives K) (keys : Real.Branches K)

abbrev EchoCoupled := {x : Coupled P keys // NativeReceiverSegments.allowed .echo x.1.1.phase}

abbrev EchoCoupled.shadow (x : EchoCoupled P keys) := x.1.1.1
abbrev EchoCoupled.role (x : EchoCoupled P keys) := x.1.1.2

variable {QA V SC : Type} [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq QA]
  (S : ProofInterface.Scheme QA V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC) (ρ : ReceiverMachine.Tape P SC) (z : P.Message)
  (G : ProofInterface.Tables K QA V)

noncomputable def echoRoute (x : EchoCoupled P keys) (cmd : SessionCommand P) :
    SessionReply P × EchoCoupled P keys :=
  let next := coupledRoute P ρ z S G keys x.1 cmd
  (next.1,⟨next.2,by
    by_cases h : cut x.1.1.1 cmd = none
    · simpa only [next,coupledRoute,dite_eq_left h] using
        NativeReceiverSegments.route_phase .echo x.1.1.1 cmd x.2
    · simpa only [next,coupledRoute,dite_eq_right h] using x.2⟩)

end Echo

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
variable (keys : Real.Branches (I.K i))
variable (Z A : Controller O) {R : Type} [Fintype R]

local notation "M" => endpoint I i pub
local notation "N" => withRoute M (postRoute Base ρ z S G)
local notation "word" => I.publicWord i {1} pub
local notation "Both" => EchoCoupled Base keys
local notation "left" => EchoCoupled.shadow Base keys
local notation "right" => EchoCoupled.role Base keys
local notation "routeBoth" => echoRoute Base keys S ρ z G
local notation "stop" => (fun (s : Cursor O i Both) q => shadowStop I i pub (cursorMap left s) q)

def cursorNotice (s : Cursor O i (Short I i pub)) (q : NativeReplay.Request)
    (o : Notice (Base).MessageCipher) : Cursor O i (Short I i pub) :=
  (NativeReceiverSegments.applyNotice I i pub (Snapshot.capture s) q o).restore s.table

noncomputable def echoRead : Leaf O i (Short I i pub) → World Z A (R := R) i → ℝ
  | .pending s q, ψ =>
    match NativeReceiverSegments.event I i pub (.pending (Snapshot.capture s) q) with
    | some (.echo x offer) =>
      let next := cursorNotice I i pub s q (splitNotice Base ρ z keys x offer)
      match SplitEcho.extract (ρ.echoes false) (ρ.echoes true) x,offer with
      | some b,none => (NativeReplay.run Z A M word (shadowStop I i pub) (next.rank+1) next).score
          (lateRead I i pub ρ z keys b Z A) ψ
      | _,_ => accept Z A M word next ψ
    | _ => 0
  | .output b, ψ => if b then ‖ψ‖ ^ 2 else 0
  | .exhausted, _ => 0

private theorem echoed_request (s : Cursor O i Both) (q : NativeReplay.Request) (h : stop s q = true) :
    ∃ w x offer, q = .side (.schedule w) ∧
      (I.realQuery i pub).decode w = some .deliverToSender ∧
      (left s.endpoint).phase = .echo offer ∧
      (left s.endpoint).incoming[(left s.endpoint).nextSender]? = some (.inr x) := by
  have phase := s.endpoint.2
  change NativeReceiverSegments.allowed .echo (left s.endpoint).phase at phase
  change ((decoded M q).bind (cut (left s.endpoint))).isSome = true at h
  cases q with
  | environment act =>
    cases act with
    | party j w =>
      cases e : (I.partyInput i pub).decode w with
      | none => simp [decoded,endpoint,e] at h
      | some cmd =>
        fin_cases j <;> cases cmd <;> cases ph : (left s.endpoint).phase <;>
          simp [decoded,endpoint,e,cut,ph,NativeReceiverSegments.allowed] at h phase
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
          | echo offer =>
            cases hq : (left s.endpoint).incoming[(left s.endpoint).nextSender]? with
            | none => simp [decoded,endpoint,e,cut,ph,hq] at h
            | some packet =>
              cases packet <;> simp [decoded,endpoint,e,cut,ph,hq] at h
              exact ⟨w,_,_,rfl,e,rfl,rfl⟩
          | _ => simp [decoded,endpoint,e,cut,ph] at h
        | _ => simp [decoded,endpoint,e,cut] at h
    | _ => contradiction

include S ρ z G in
private theorem echo_leaf (s : Cursor O i Both) (q : NativeReplay.Request) (h : stop s q = true)
    (ψ : World Z A (R := R) i) :
    echoRead I i pub ρ z keys Z A (.pending (cursorMap left s) q) ψ =
      NativeReplay.native Z A N word (.pending (cursorMap right s) q) ψ := by
  obtain ⟨w,x,offer,rfl,decode,phase,queued⟩ := echoed_request I i pub keys s q h
  let root := cursorMap (fun x : Both => x.val) s
  obtain ⟨next,shadow,role⟩ := echo_cursor I i pub S ρ z G keys root w x offer decode phase queued
  have event : NativeReceiverSegments.event I i pub (.pending (Snapshot.capture (cursorMap left s))
      (.side (.schedule w))) = some (.echo x offer) := by
    simp only [NativeReceiverSegments.event,NativeCutMap.decoded,endpoint,decode,Option.map_some]
    change cut (left s.endpoint) (.network .deliverToSender) = _
    simp [cut,phase,queued]
  have finish (done : (Coupled.shadow Base next.endpoint).phase = .closed) :
      accept Z A M word (cursorMap (Coupled.shadow Base) next) ψ =
      accept Z A N word (cursorMap (Coupled.role Base) next) ψ := by
    let fin : Cursor O i (ClosedCoupled Base keys) := cursorMap (fun _ => ⟨next.endpoint,done⟩) next
    exact closed_accept I i pub S ρ z G keys Z A fin ψ
  have terminal (wait : splitNotice Base ρ z keys x offer ≠ .wait) :
      (Coupled.shadow Base next.endpoint).phase = .closed := by
    have effect := congrArg (fun t : Cursor O i (Short I i pub) => t.endpoint.phase) shadow
    dsimp only [cursorMap,Snapshot.restore] at effect
    rw [effect]
    cases notice : splitNotice Base ρ z keys x offer with
    | wait => contradiction
    | abort => rfl
    | send ct => rfl
  change cursorMap (Coupled.role Base) next = sideStep N (cursorMap right s) (.schedule w) at role
  change cursorMap (Coupled.shadow Base) next = cursorNotice I i pub (cursorMap left s) (.side (.schedule w)) _ at shadow
  simp only [echoRead,event,NativeReplay.native,NativeReplay.Request.route]
  rw [← role,← shadow]
  cases extracted : SplitEcho.extract (ρ.echoes false) (ρ.echoes true) x with
  | none => exact finish (terminal (by simp [splitNotice,extracted]))
  | some b =>
    cases offer with
    | some m => exact finish (terminal (by simp [splitNotice,extracted]))
    | none =>
      have chosen := echo_choice I i pub S ρ z G keys root w x b decode phase queued extracted
      change (sideStep N (cursorMap right s) (.schedule w)).endpoint.2.choice = some b at chosen
      rw [← role] at chosen
      have waiting : NativeReceiverSegments.allowed .offer (Coupled.shadow Base next.endpoint).phase := by
        have effect := congrArg (fun t : Cursor O i (Short I i pub) => t.endpoint.phase) shadow
        dsimp only [cursorMap,Snapshot.restore] at effect
        rw [effect]
        simp [cursorNotice,Snapshot.restore,NativeReceiverSegments.applyNotice,NativeReceiverSegments.allowed,
          splitNotice,extracted,install]
      let pending : Cursor O i (LateCoupled Base keys b) :=
        cursorMap (fun _ => ⟨next.endpoint,waiting,chosen⟩) next
      exact late_scheduled_score I i pub S ρ z G keys b Z A pending (next.rank+1) (by
        change next.rank < next.rank+1
        omega) ψ

include S ρ z G in
theorem echo_scheduled_score (s : Cursor O i Both) (fuel : ℕ) (enough : s.rank < fuel)
    (v : World Z A (R := R) i) :
    (NativeReplay.run Z A M word (shadowStop I i pub) fuel (cursorMap left s)).score
        (echoRead I i pub ρ z keys Z A) v = accept Z A N word (cursorMap right s) v := by
  let t := NativeReplay.run (R := R) Z A (withRoute M routeBoth) word stop fuel s
  have no_cut (x : Cursor O i Both) (q : NativeReplay.Request) (before : stop x q = false)
      (cmd : SessionCommand Base) (eq : decoded M q = some cmd) : cut (left x.endpoint) cmd = none := by
    change ((decoded M q).bind (cut (left x.endpoint))).isSome = false at before
    rw [eq] at before
    change (cut (left x.endpoint) cmd).isSome = false at before
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp before)
  have routeShadow := NativeCutMap.run_map M routeBoth left Z A (R := R) word (shadowStop I i pub) stop
    (fun _ _ => rfl) (fun x q h cmd e => coupled_replay Base ρ z S G keys x.endpoint.1 cmd
      (no_cut x q h cmd e)) fuel s
  have routeRole := NativeCutMap.run_map N routeBoth right Z A (R := R) word (programStop I i pub) stop
    (fun x q => programStop_eq I i pub keys (cursorMap Subtype.val x) q)
    (fun x q h cmd e => coupled_role Base ρ z S G keys x.endpoint.1 cmd (no_cut x q h cmd e)) fuel s
  rw [← run_native Z A N word (programStop I i pub) fuel (cursorMap right s) v enough,
    routeShadow,routeRole,score_map,score_map]
  apply score_equal_on t (Leaf.validCut stop) _ _
    (runWith_valid Z A (withRoute M routeBoth) word (nativeEmitters Z A) stop fuel s) _ v
  intro leaf valid ψ
  cases leaf with
  | output b => rfl
  | exhausted => rfl
  | pending x q => exact echo_leaf I i pub S ρ z G keys Z A x q valid.1 ψ

end EchoOT.NativeImplementation.Receiver
