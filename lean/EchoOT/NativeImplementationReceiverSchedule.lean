module

public import EchoOT.NativeImplementationReceiverReplay
public import EchoOT.NativeCutMap
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.Execution
import all EchoOT.NativeCutMap
import all EchoOT.NativeImplementationReceiverNormalize
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.HonestSimulationContext
import all EchoOT.LocalUC
import all EchoOT.NativeReplay

/-!
# A common native scheduler for the split replay and receiver role

Both endpoints observe the same native actor branches and retain the
same unnormalized state. The endpoint comparison stops only at the
delivered echo or the honest offer that completes a pending transfer.
-/

public section

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine ReceiverAfterChallenge NativeReplay NativeCutMap HonestSimulation
open scoped BigOperators Classical

variable {K QA V SC : Type} (P : Real.Primitives K) (tape : Tape P SC) (zero : P.Message)
  (scheme : ProofInterface.Scheme QA V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC)
  [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq QA]

def roleCut (x : RoleState P) : SessionCommand P → Bool
  | .network .deliverToSender =>
    match x.1.phase, x.1.fromReceiver[x.1.nextToSender]? with
    | .echo _, some (.echo _) => true
    | _,_ => false
  | .honestParty i (.offer _ _) =>
    i == 0 && match x.1.phase with | .pending _ _ => true | _ => false
  | _ => false

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
theorem roleCut_eq (keys : Real.Branches K) (s : St P) (x : RoleState P)
    (rel : Related P keys s x) (cmd : SessionCommand P) :
    roleCut P x cmd = (cut s cmd).isSome := by
  have ph := rel.2
  unfold SamePhase at ph
  have queued := rel.1.receiver
  have pos := rel.1.toSender
  cases cmd with
  | honestParty i cmd =>
    fin_cases i
    · cases cmd with
      | offer a b =>
        cases st : s.phase with
        | echo offer => rw [st] at ph; simp [roleCut,cut,st,ph.1]
        | closed => rw [st] at ph; simp [roleCut,cut,st,ph]
        | late =>
          rw [st] at ph
          obtain ⟨b,phase,ideal⟩ := ph
          simp [roleCut,cut,st,phase]
      | _ => rfl
    · cases cmd <;> rfl
  | corruptParty i cmd => rfl
  | network q =>
    cases q with
    | deliverToSender =>
      have get : x.1.fromReceiver[x.1.nextToSender]? =
          s.incoming[s.nextSender]?.map (ReceiverBeforeFlight.unpack (P := P)) := by
        rw [queued,pos,Array.getElem?_map]
      cases st : s.phase with
      | echo offer =>
        rw [st] at ph
        cases a : s.incoming[s.nextSender]? with
        | none => simp [roleCut,cut,st,ph.1,get,a]
        | some p => cases p <;> simp [roleCut,cut,st,ph.1,get,a,ReceiverBeforeFlight.unpack]
      | late =>
        rw [st] at ph
        obtain ⟨_,phase,_⟩ := ph
        cases a : s.incoming[s.nextSender]? <;> simp [roleCut,cut,st,phase,get,a]
      | closed =>
        rw [st] at ph
        cases a : s.incoming[s.nextSender]? <;> simp [roleCut,cut,st,ph,get,a]
    | _ => rfl

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
private theorem no_party_reply (s : St P) (i : Fin 2) (cmd : Ideal.Input P.Message) :
    (party i cmd s).1 = none := by
  fin_cases i <;> cases cmd <;> cases st : s.phase with
  | closed | late => simp [party,st]
  | echo m => cases m <;> simp [party,st]

theorem ordinary_route (H : ProofInterface.Tables K QA V) (keys : Real.Branches K)
    (s : St P) (x : RoleState P) (cmd : SessionCommand P)
    (before : cut s cmd = none) (rel : Related P keys s x) :
    (postRoute P tape zero scheme H x cmd).1 = (route s cmd).1 ∧
      Related P keys (route s cmd).2 (postRoute P tape zero scheme H x cmd).2 := by
  cases cmd with
  | honestParty i a =>
    fin_cases i
    · have related := sender_step P keys s x a before rel
      change (postRoute P tape zero scheme H x (.honestParty 0 a)).1 =
        (route s (.honestParty 0 a)).1 ∧
        Related P keys (route s (.honestParty 0 a)).2 (postRoute P tape zero scheme H x (.honestParty 0 a)).2
      simpa [route,Execution.route,postRoute,no_party_reply] using related
    · exact ⟨rfl,rel⟩
  | corruptParty i a =>
    fin_cases i
    · exact ⟨rfl,rel⟩
    · cases a <;> cases p : s.phase with
      | closed | late => exact ⟨rfl,rel⟩
      | echo m => cases m <;> exact ⟨rfl,rel⟩
  | network q =>
    have steps := network_step P tape zero scheme H keys s x q before rel
    unfold postRoute route
    simp only [Execution.route]
    generalize h : (ReceiverMachine.netStep P scheme tape zero x.1 q).run H x.2 = answer at steps ⊢
    generalize h' : wire s q = update at steps ⊢
    obtain ⟨⟨reply,next⟩,G,i⟩ := answer
    obtain ⟨r,t⟩ := update
    exact ⟨congrArg Execution.Reply.network steps.1,steps.2.2⟩

abbrev Coupled (keys : Real.Branches K) :=
  {x : St P × RoleState P // Related P keys x.1 x.2}

abbrev Coupled.shadow {keys : Real.Branches K} (x : Coupled P keys) := x.1.1
abbrev Coupled.role {keys : Real.Branches K} (x : Coupled P keys) := x.1.2

/-- Both projections of this private paired state follow the original
command routes between their corresponding measured cuts. -/
noncomputable def coupledRoute (H : ProofInterface.Tables K QA V) (keys : Real.Branches K)
    (x : Coupled P keys) (cmd : SessionCommand P) : SessionReply P × Coupled P keys :=
  if before : cut x.1.1 cmd = none then
    ((route x.1.1 cmd).1, ⟨((route x.1.1 cmd).2,(postRoute P tape zero scheme H x.1.2 cmd).2),
      (ordinary_route P tape zero scheme H keys x.1.1 x.1.2 cmd before x.2).2⟩)
  else (.party none,x)

theorem coupled_replay (H : ProofInterface.Tables K QA V) (keys : Real.Branches K)
    (x : Coupled P keys) (cmd : SessionCommand P) (before : cut x.1.1 cmd = none) :
    route x.1.1 cmd = Prod.map id (fun y : Coupled P keys => y.1.1)
      (coupledRoute P tape zero scheme H keys x cmd) := by
  simp [coupledRoute,before]

theorem coupled_role (H : ProofInterface.Tables K QA V) (keys : Real.Branches K)
    (x : Coupled P keys) (cmd : SessionCommand P) (before : cut x.1.1 cmd = none) :
    postRoute P tape zero scheme H x.1.2 cmd = Prod.map id (fun y : Coupled P keys => y.1.2)
      (coupledRoute P tape zero scheme H keys x cmd) := by
  simp only [coupledRoute,dite_eq_left before,Prod.map_apply,id_eq]
  exact Prod.ext (ordinary_route P tape zero scheme H keys x.1.1 x.1.2 cmd before x.2).1 rfl

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
private theorem route_stays_closed (s : St P) (closed : s.phase = .closed) (cmd : SessionCommand P) :
    (route s cmd).2.phase = .closed := by
  cases cmd with
  | honestParty i a =>
    fin_cases i <;> cases a <;> simp [route,Execution.route,party,closed]
  | corruptParty i a =>
    fin_cases i <;> cases a <;> simp [route,Execution.route,party,closed]
  | network q =>
    cases q with
    | deliverToSender =>
      cases h : s.incoming[s.nextSender]? <;> simp [route,Execution.route,wire,h,closed]
    | deliverToReceiver =>
      by_cases ready : s.nextReceiver < s.outgoing.size <;> simp [route,Execution.route,wire,ready,closed]
    | _ => simp [route,Execution.route,wire,closed]

abbrev ClosedCoupled (keys : Real.Branches K) := {x : Coupled P keys // x.1.1.phase = .closed}

noncomputable def closedRoute (H : ProofInterface.Tables K QA V) (keys : Real.Branches K)
    (x : ClosedCoupled P keys) (cmd : SessionCommand P) : SessionReply P × ClosedCoupled P keys :=
  let next := coupledRoute P tape zero scheme H keys x.1 cmd
  (next.1,⟨next.2,by
    have noCut := ReceiverAfterChallenge.closed_no_cut x.1.1.1 x.2 cmd
    simpa only [next,coupledRoute,dite_eq_left noCut] using route_stays_closed P x.1.1.1 x.2 cmd⟩)

section Native

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)
local notation "Base" => I.primitives i pub
local instance : AddCommGroup (I.K i) := I.group i
local instance : DecidableEq (I.K i) := I.eqKey i
local instance : DecidableEq (Base).Challenge := I.eqChallenge i pub

variable (S : ProofInterface.Scheme QA V (ProofInterface.Statement (I.primitives i pub))
    (ProofInterface.Witness (I.primitives i pub)) (I.primitives i pub).Proof
    (I.primitives i pub).ProofCoins SC)
  (ρ : ReceiverMachine.Tape (I.primitives i pub) SC) (z : (I.primitives i pub).Message)
  (G : ProofInterface.Tables (I.K i) QA V)
local notation "M" => endpoint I i pub
local notation "ProofWord" => I.publicWord i {1} pub
local notation "Shadow" => St Base
local notation "Role" => RoleState Base
local notation "roleRoute" => postRoute Base ρ z S G
local notation "N" => (withRoute (U := Role) M roleRoute)

@[expose] noncomputable def eagerRoleRoute
    (S : ProofInterface.Scheme QA V (ProofInterface.Statement Base) (ProofInterface.Witness Base)
      (Base).Proof (Base).ProofCoins SC)
    (ρ : ReceiverMachine.Tape Base SC) (z : (Base).Message)
    (G : ProofInterface.Tables (I.K i) QA V) (x : Role) (cmd : SessionCommand Base) :
    SessionReply Base × Role :=
  Prod.map id (normalize Base ρ z) (postRoute Base ρ z S G x cmd)

abbrev HonestRole := {x : Role // x.2.corruptSender = false}

noncomputable def honestRoleRoute
    (S : ProofInterface.Scheme QA V (ProofInterface.Statement Base) (ProofInterface.Witness Base)
      (Base).Proof (Base).ProofCoins SC)
    (ρ : ReceiverMachine.Tape Base SC) (z : (Base).Message)
    (G : ProofInterface.Tables (I.K i) QA V) (x : HonestRole I i pub) (cmd : SessionCommand Base) :
    SessionReply Base × HonestRole I i pub :=
  let y := postRoute Base ρ z S G x.1 cmd
  (y.1,⟨y.2,(postRoute_keeps_honest Base ρ z S G x.1 cmd).trans x.2⟩)

include S ρ z G in
theorem normalize_accept (Z A : Controller O) {R : Type} [Fintype R]
    (s : Cursor O i (HonestRole I i pub)) (v : EuclideanSpace ℂ (Joint Z A i R)) :
    accept Z A N ProofWord (cursorMap (fun x : HonestRole I i pub => x.val) s) v =
      accept Z A (withRoute M (eagerRoleRoute I i pub S ρ z G)) ProofWord
        (cursorMap (fun x : HonestRole I i pub => normalize Base ρ z x.1) s) v := by
  let raw := honestRoleRoute I i pub S ρ z G
  let E := withRoute M (eagerRoleRoute I i pub S ρ z G)
  have plain := accept_map N raw (fun x : HonestRole I i pub => x.val) (fun x q => rfl) Z A ProofWord s v
  have eager := accept_map E raw (fun x => normalize Base ρ z x.1)
    (fun x q => postRoute_normalize Base ρ z S G x.1 x.2 q) Z A ProofWord s v
  exact plain.trans eager.symm

def shadowStop (s : Cursor O i Shadow) (q : NativeReplay.Request) : Bool :=
  ((decoded M q).bind (cut s.endpoint)).isSome

def programStop (s : Cursor O i Role) (q : NativeReplay.Request) : Bool :=
  ((decoded M q).map (roleCut Base s.endpoint)).getD false

variable (keys : Real.Branches (I.K i))
local notation "Both" => Coupled Base keys
local notation "left" => (Coupled.shadow Base (keys := keys))
local notation "right" => (Coupled.role Base (keys := keys))
local notation "r" => coupledRoute Base ρ z S G keys
local notation "stopBoth" => (fun (u : Cursor O i Both) q => shadowStop I i pub (cursorMap left u) q)

theorem programStop_eq (s : Cursor O i Both) (q : NativeReplay.Request) :
    programStop I i pub (cursorMap right s) q = stopBoth s q := by
  change ((decoded M q).map (roleCut Base s.endpoint.1.2)).getD false =
    ((decoded M q).bind (cut s.endpoint.1.1)).isSome
  cases h : decoded M q with
  | none => rfl
  | some cmd => exact roleCut_eq Base keys _ _ s.endpoint.2 cmd

private theorem cut_false (s : Cursor O i Both) (q : NativeReplay.Request)
    (h : stopBoth s q = false) (cmd : SessionCommand Base) (decodedCmd : decoded M q = some cmd) :
    cut s.endpoint.1.1 cmd = none := by
  change ((decoded M q).bind (cut s.endpoint.1.1)).isSome = false at h
  rw [decodedCmd] at h
  change (cut s.endpoint.1.1 cmd).isSome = false at h
  cases result : cut s.endpoint.1.1 cmd with
  | none => rfl
  | some boundary => simp [result] at h

variable (Z A : Controller O) {R : Type} [Fintype R]

include S ρ z G in
/-- Every native history up to either split-replay boundary has the same
Born weight and retained actor state on the receiver role's endpoint.
The supplied readouts can use either related view of the terminal cursor. -/
theorem scheduled_prefix_score (fuel : ℕ) (s : Cursor O i Both)
    (phaseRead : Leaf O i Shadow → EuclideanSpace ℂ (Joint Z A i R) → ℝ)
    (roleRead : Leaf O i Role → EuclideanSpace ℂ (Joint Z A i R) → ℝ)
    (same : ∀ b : Leaf O i Both, ∀ v,
      phaseRead (leafMap left b) v = roleRead (leafMap right b) v)
    (v : EuclideanSpace ℂ (Joint Z A i R)) :
    (NativeReplay.run (R := R) Z A M ProofWord (shadowStop I i pub) fuel (cursorMap left s)).score phaseRead v =
      (NativeReplay.run (R := R) Z A N ProofWord (programStop I i pub) fuel (cursorMap right s)).score roleRead v := by
  have replay := NativeCutMap.run_map M r left Z A (R := R) ProofWord (shadowStop I i pub) stopBoth
    (fun _ _ => rfl) (fun u q h c d => coupled_replay Base ρ z S G keys u.endpoint c
      (cut_false I i pub keys u q h c d)) fuel s
  have role := NativeCutMap.run_map N r right Z A (R := R) ProofWord (programStop I i pub) stopBoth
    (programStop_eq I i pub keys)
    (fun u q h c d => coupled_role Base ρ z S G keys u.endpoint c
      (cut_false I i pub keys u q h c d)) fuel s
  rw [replay,role, NativeCutMap.score_map,NativeCutMap.score_map]
  congr 1
  funext b u
  exact same b u

include S ρ z G in
/-- The closed sender state keeps serving queue and oracle operations.
Both sides therefore have exactly the same scheduled terminal score. -/
theorem closed_accept (s : Cursor O i (ClosedCoupled Base keys))
    (v : EuclideanSpace ℂ (Joint Z A i R)) :
    accept Z A M ProofWord (cursorMap (fun x : ClosedCoupled Base keys => x.1.1.1) s) v =
      accept Z A N ProofWord (cursorMap (fun x : ClosedCoupled Base keys => x.1.1.2) s) v := by
  let l := fun x : ClosedCoupled Base keys => x.1.1.1
  let rr := fun x : ClosedCoupled Base keys => x.1.1.2
  let driver := closedRoute Base ρ z S G keys
  have leftEq : ∀ x cmd, (M).route (l x) cmd = Prod.map id l (driver x cmd) :=
    fun x cmd => coupled_replay Base ρ z S G keys x.1 cmd
      (ReceiverAfterChallenge.closed_no_cut x.1.1.1 x.2 cmd)
  have rightEq : ∀ x cmd, (N).route (rr x) cmd = Prod.map id rr (driver x cmd) :=
    fun x cmd => coupled_role Base ρ z S G keys x.1 cmd
      (ReceiverAfterChallenge.closed_no_cut x.1.1.1 x.2 cmd)
  exact (accept_map M driver l leftEq Z A ProofWord s v).trans
    (accept_map N driver rr rightEq Z A ProofWord s v).symm

end Native

end EchoOT.NativeImplementation.Receiver
