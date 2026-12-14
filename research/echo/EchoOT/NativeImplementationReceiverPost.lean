module

public import EchoOT.NativeImplementationReceiverContinuation
public import EchoOT.NativeReceiverPhases
import all EchoOT.LocalUC
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeImplementationReceiverReplay
import all EchoOT.ReceiverMachine
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.NativeReceiverPhases

/-! The late offer consumes only the measured environment command. The
ideal receiver's private release can be deferred until its next activation. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine ReceiverAfterChallenge NativeReplay NativeReplayScheduler HonestSimulation

section Typed

variable {K QA V SC : Type} (P : Real.Primitives K)
  (S : ProofInterface.Scheme QA V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC) (tape : ReceiverMachine.Tape P SC) (zero : P.Message)
  [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq QA]

/-- After a unique echo, the ideal choice remains fixed through all later
ordinary commands, including a malformed packet that closes the session. -/
theorem offer_choice_preserved (H : ProofInterface.Tables K QA V) (keys : Real.Branches K)
    (s : St P) (x : RoleState P) (phase : NativeReceiverSegments.allowed .offer s.phase)
    (rel : Related P keys s x) (cmd : SessionCommand P) :
    (postRoute P tape zero S H x cmd).2.2.choice = x.2.choice := by
  have normalized := related_normalized P tape zero keys s x rel
  have synced : (ReceiverMachine.sync P tape zero x.1).run H x.2 = (x.1,H,x.2) := by
    rw [sync_normalize P tape zero H x,normalized]
  have active : x.1.phase = .closed ∨ ∃ b, x.1.phase = .pending keys b := by
    cases ph : s.phase with
    | echo offer => simp [NativeReceiverSegments.allowed,ph] at phase
    | late =>
      obtain ⟨b,h,_⟩ : ∃ b, x.1.phase = .pending keys b ∧
          x.2 = (Ideal.inputStep 1 (.choose b) (Ideal.initial _ {1})).2 := by
        simpa only [SamePhase,ph] using rel.2
      exact .inr ⟨b,h⟩
    | closed => exact .inl (by simpa only [SamePhase,ph] using rel.2)
  cases cmd with
  | corruptParty => rfl
  | honestParty j cmd =>
    fin_cases j
    · change (Ideal.inputStep 0 cmd x.2).2.choice = x.2.choice
      rcases x.2 with ⟨corr,offer,choice,delivered⟩
      cases cmd <;> cases offer <;> cases delivered <;> cases corr <;> rfl
    · rfl
  | network q =>
    have same : ((ReceiverMachine.netStep P S tape zero x.1 q).run H x.2).2.2 = x.2 := by
      rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind,synced]
      cases q <;> dsimp only
      case readSender | readReceiver | injectSender | injectReceiver => rfl
      case deliverToReceiver => cases x.1.fromSender[x.1.nextToReceiver]? <;> rfl
      case deliverToSender =>
        cases p : x.1.fromReceiver[x.1.nextToSender]? with
        | none => rfl
        | some packet =>
          rcases active with closed | ⟨b,pending⟩
          · cases packet <;> simp [ReceiverMachine.deliver,closed,ReceiverMachine.Program.run_bind,
              ReceiverMachine.Program.run]
          · cases packet <;> simp [ReceiverMachine.deliver,pending,ReceiverMachine.Program.run_bind,
              ReceiverMachine.Program.run]
    exact congrArg Ideal.State.choice same

end Typed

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

local notation "M" => endpoint I i pub
local notation "N" => withRoute M (postRoute Base ρ z S G)
local notation "E" => withRoute M (eagerRoleRoute I i pub S ρ z G)
local notation "W" => I.publicWord i {1} pub
local notation "Role" => RoleState Base
local notation "eager" => normalize Base ρ z

variable (Z A : Controller O) {R : Type} [Fintype R]

include S ρ z G in
theorem normalize_same_accept (s : Cursor O i (RoleState (I.primitives i pub)))
    (honest : s.endpoint.2.corruptSender = false) (v : World Z A (R := R) i) :
    accept Z A N W s v = accept Z A N W (cursorMap eager s) v := by
  let t : Cursor O i (HonestRole I i pub) := cursorMap (fun _ => ⟨s.endpoint,honest⟩) s
  let u : Cursor O i (HonestRole I i pub) := cursorMap
    (fun x => ⟨eager x.1, (normalize_keeps_sender Base ρ z x.1).2.trans x.2⟩) t
  have left := normalize_accept I i pub S ρ z G Z A t v
  have right := normalize_accept I i pub S ρ z G Z A u v
  have idempotent : cursorMap (fun x => eager x.val) u = cursorMap eager s := by
    unfold u t cursorMap
    simp only [normalize_idempotent]
  rw [idempotent] at right
  exact left.trans right.symm

variable (keys : Real.Branches (I.K i))
local notation "Both" => Coupled Base keys
local notation "left" => (Coupled.shadow Base (keys := keys))
local notation "right" => (Coupled.role Base (keys := keys))

include S ρ z G in
theorem echo_choice (s : Cursor O i Both) (word : Word) (echo : (Base).Challenge) (b : Bool)
    (decode : (I.realQuery i pub).decode word = some .deliverToSender)
    (phase : (left s.endpoint).phase = .echo none)
    (queued : (left s.endpoint).incoming[(left s.endpoint).nextSender]? = some (.inr echo))
    (unique : SplitEcho.extract (ρ.echoes false) (ρ.echoes true) echo = some b) :
    ((sideStep N (cursorMap right s) (.schedule word)).endpoint).2.choice = some b := by
  let x := right s.endpoint
  have queues := s.endpoint.2.1
  have active := s.endpoint.2.2
  change SamePhase Base keys (left s.endpoint) x at active
  unfold SamePhase at active
  rw [phase] at active
  obtain ⟨inEcho,offered⟩ := active
  have initial : x.2 = Ideal.initial _ {1} := offered
  have packet : x.1.fromReceiver[x.1.nextToSender]? = some (.echo echo) := by
    dsimp only [x]
    rw [queues.receiver,queues.toSender,Array.getElem?_map,queued]
    rfl
  let advanced := {x.1 with nextToSender := x.1.nextToSender + 1}
  have run : (ReceiverMachine.netStep Base S ρ z x.1 .deliverToSender).run G x.2 =
      let (next,G,i) := (ReceiverMachine.deliver Base S ρ z advanced (.echo echo)).run G x.2
      ((.ok,next),G,i) := by
    rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind]
    simp [ReceiverMachine.sync,inEcho,ReceiverMachine.Program.run,packet,advanced,ReceiverMachine.Program.run_bind]
  have honest := ReceiverMachine.echo_before_offer Base S ρ z advanced keys inEcho echo b unique G
  have decoded : (M).networkQuery.decode word = some .deliverToSender := decode
  simp only [sideStep,withRoute,decoded,call,acknowledge,cursorMap]
  change (((ReceiverMachine.netStep Base S ρ z x.1 .deliverToSender).run G x.2).2.2).choice = _
  rw [run,initial,honest]
  rfl

include S ρ z G in
/-- The native role's late-offer branch and the split replay publish the
same selected ciphertexts and have exactly equal terminal scores. -/
theorem late_native_score (s : Cursor O i Both) (word : Word) (l r : (Base).Message) (bit : Bool)
    (decode : (I.partyInput i pub).decode word = some (.offer l r))
    (phase : (left s.endpoint).phase = .late)
    (choice : (right s.endpoint).1.phase = .pending keys bit)
    (v : World Z A (R := R) i) :
    NativeReplay.native Z A N W (.pending (cursorMap right s) (.environment (.party 0 word))) v =
      accept Z A M W ((NativeReceiverSegments.applyNotice I i pub
        (Snapshot.capture (cursorMap left s)) (.environment (.party 0 word))
        (.send (splitCipher Base ρ z keys bit (fun j => Ideal.select l r j)))).restore s.table) v := by
  obtain ⟨b,t,pending,shadow,role⟩ := late_cursor I i pub S ρ z G keys s word l r decode phase
  have h : b = bit := by injection pending.symm.trans choice
  subst b
  let raw : Cursor O i Role := cursorMap (fun x => senderInput Base (right x) (.offer l r))
    {s with envLeft := s.envLeft - 1, mail := .reply []}
  have decoded : (M).partyInput.decode word = some (.offer l r) := decode
  have step : envStep N (cursorMap right s) (.party 0 word) = .resume raw := by
    simp only [envStep,withRoute,routeWord,decoded,call,postRoute,ite_true,acknowledge,
      encodeReply,cursorMap,raw]
  have eagerStep : envStep E (cursorMap right s) (.party 0 word) = .resume (cursorMap eager raw) := by
    simp only [envStep,withRoute,routeWord,decoded,call,eagerRoleRoute,postRoute,Prod.map_apply,
      ite_true,id_eq,acknowledge,encodeReply,cursorMap,raw]
  have related := s.endpoint.2.2
  change SamePhase Base keys (left s.endpoint) (right s.endpoint) at related
  unfold SamePhase at related
  rw [phase] at related
  obtain ⟨b,_,ideal⟩ := related
  have honest : raw.endpoint.2.corruptSender = false := by
    change (Ideal.inputStep 0 (.offer l r) (right s.endpoint).2).2.corruptSender = false
    rw [ideal]
    rfl
  have target := Progress.resume.inj (eagerStep.symm.trans role)
  have endScore := closed_accept I i pub S ρ z G keys Z A t v
  rw [shadow,← target] at endScore
  simp only [NativeReplay.native,NativeReplay.Request.route,step]
  exact (normalize_same_accept I i pub S ρ z G Z A raw honest v).trans endScore.symm

end EchoOT.NativeImplementation.Receiver
