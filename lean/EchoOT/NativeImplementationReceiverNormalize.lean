module

public import EchoOT.NativeImplementationReceiver
public import EchoOT.NativeReceiverReplay
import all EchoOT.ReceiverMachine

/-!
# Normalize a pending ideal receiver delivery

The actual receiver role synchronizes on the next network request. The
split replay records the same encrypted output when the honest offer binds.
Normalization advances only this private release and poll.
-/

public section

namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine

variable {K A V SC : Type} (P : Real.Primitives K) (tape : Tape P SC)
  (zero : P.Message)

abbrev RoleState (P : Real.Primitives K) := State P × Ideal.State P.Message

/-- The analysis may project a ready, pending role onto the state after its
mandatory synchronization. This projection uses the same private selected
value, coins, and installed ideal state as the port program. -/
@[expose] def normalize (x : RoleState P) : RoleState P :=
  match x.1.phase with
  | .pending keys b =>
    match Ideal.readiness x.2 with
    | .ready =>
      let released := (Ideal.scheduleStep .release x.2).2
      let (out, next) := Ideal.inputStep 1 .poll released
      let role := match out with
        | some (.received m) => ReceiverMachine.finish P tape zero x.1 keys b m
        | _ => ReceiverMachine.abort P x.1
      (role,next)
    | _ => x
  | _ => x

private theorem release_not_ready (i : Ideal.State P.Message) (notReady : Ideal.readiness i ≠ .ready) :
    (Ideal.scheduleStep .release i).2 = i := by
  cases h : Ideal.readiness i <;> simp [Ideal.scheduleStep,h] at notReady ⊢

theorem sync_normalize [DecidableEq A] (H : ProofInterface.Tables K A V) (x : RoleState P) :
    (ReceiverMachine.sync P tape zero x.1).run H x.2 =
      ((normalize P tape zero x).1,H,(normalize P tape zero x).2) := by
  cases st : x.1.phase with
  | addresses | echo | closed => simp [normalize,ReceiverMachine.sync,ReceiverMachine.Program.run,st]
  | pending keys b =>
    cases ready : Ideal.readiness x.2 with
    | waiting =>
      simp [normalize,ReceiverMachine.sync,ReceiverMachine.Program.run,Ideal.scheduler_reply,st,ready,
        release_not_ready P x.2 (by simp [ready])]
    | receiverStarted =>
      simp [normalize,ReceiverMachine.sync,ReceiverMachine.Program.run,Ideal.scheduler_reply,st,ready,
        release_not_ready P x.2 (by simp [ready])]
    | ready =>
      cases reply : (Ideal.inputStep 1 .poll (Ideal.scheduleStep .release x.2).2).1 with
      | none =>
        simp [normalize,ReceiverMachine.sync,ReceiverMachine.Program.run,Ideal.scheduler_reply,st,ready,reply]
      | some r =>
        cases r <;> simp [normalize,ReceiverMachine.sync,ReceiverMachine.Program.run,Ideal.scheduler_reply,
          st,ready,reply]

theorem normalize_shape (x : RoleState P) :
    normalize P tape zero x = x ∨ (normalize P tape zero x).1.phase = .closed := by
  cases st : x.1.phase with
  | addresses | echo | closed => exact Or.inl (by simp [normalize,st])
  | pending keys b =>
    cases ready : Ideal.readiness x.2 with
    | waiting | receiverStarted => exact Or.inl (by simp [normalize,st,ready])
    | ready =>
      apply Or.inr
      cases reply : (Ideal.inputStep 1 .poll (Ideal.scheduleStep .release x.2).2).1 with
      | none => simp [normalize,st,ready,reply,ReceiverMachine.abort]
      | some r => cases r <;> simp [normalize,st,ready,reply,ReceiverMachine.finish,ReceiverMachine.abort]

theorem normalize_idempotent (x : RoleState P) :
    normalize P tape zero (normalize P tape zero x) = normalize P tape zero x := by
  rcases normalize_shape P tape zero x with unchanged | closed
  · exact congrArg (normalize P tape zero) unchanged
  · have stable (y : RoleState P) (h : y.1.phase = .closed) :
        normalize P tape zero y = y := by simp [normalize,h]
    exact stable _ closed

@[expose] def senderInput (x : RoleState P) (cmd : Ideal.Input P.Message) : RoleState P :=
  (x.1,(Ideal.inputStep 0 cmd x.2).2)

private theorem poll_keeps_sender (i : Ideal.State P.Message) :
    (Ideal.inputStep 1 .poll i).2.offer = i.offer ∧
      (Ideal.inputStep 1 .poll i).2.corruptSender = i.corruptSender := by
  rcases i with ⟨honest,offer,choice,delivery⟩
  cases offer <;> cases choice <;> cases delivery <;> exact ⟨rfl,rfl⟩

private theorem release_keeps_sender (i : Ideal.State P.Message) :
    (Ideal.scheduleStep .release i).2.offer = i.offer ∧
      (Ideal.scheduleStep .release i).2.corruptSender = i.corruptSender := by
  unfold Ideal.scheduleStep
  cases Ideal.readiness i <;> cases i.delivery <;> exact ⟨rfl,rfl⟩

theorem normalize_keeps_sender (x : RoleState P) :
    (normalize P tape zero x).2.offer = x.2.offer ∧
      (normalize P tape zero x).2.corruptSender = x.2.corruptSender := by
  cases st : x.1.phase with
  | addresses | echo | closed => simp [normalize,st]
  | pending keys b =>
    cases ready : Ideal.readiness x.2 with
    | waiting | receiverStarted => simp [normalize,st,ready]
    | ready =>
      have release := release_keeps_sender P x.2
      have poll := poll_keeps_sender P (Ideal.scheduleStep .release x.2).2
      simp only [normalize,st,ready]
      exact ⟨poll.1.trans release.1,poll.2.trans release.2⟩

private theorem sender_bound (x : RoleState P) (cmd : Ideal.Input P.Message)
    (offered : x.2.offer ≠ .empty) (honest : x.2.corruptSender = false) :
    senderInput P x cmd = x := by
  have eq : (Ideal.inputStep 0 cmd x.2).2 = x.2 := by
    cases cmd <;> cases h : x.2.offer <;> cases d : x.2.delivery <;>
      simp [Ideal.inputStep,h,d,honest] at offered ⊢
  exact Prod.ext rfl eq

/-- The analysis can advance a ready release before a later honest input.
Once an offer exists, no honest sender command can alter it. -/
theorem normalize_sender (x : RoleState P) (cmd : Ideal.Input P.Message)
    (honest : x.2.corruptSender = false) :
    normalize P tape zero (senderInput P (normalize P tape zero x) cmd) =
      normalize P tape zero (senderInput P x cmd) := by
  by_cases same : normalize P tape zero x = x
  · rw [same]
  · have ready : Ideal.readiness x.2 = .ready := by
      by_contra pending
      apply same
      cases st : x.1.phase <;> cases h : Ideal.readiness x.2 <;> simp_all [normalize]
    have offered : x.2.offer ≠ .empty := by
      intro no
      cases h : x.2.choice <;> simp [Ideal.readiness,h,no] at ready
    have kept := normalize_keeps_sender P tape zero x
    have now : (normalize P tape zero x).2.offer ≠ .empty := kept.1 ▸ offered
    rw [sender_bound P x cmd offered honest,
      sender_bound P (normalize P tape zero x) cmd now (kept.2.trans honest),
      normalize_idempotent]

variable (scheme : ProofInterface.Scheme A V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC)
  [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] [DecidableEq A]

/-- Synchronizing first or at the start of the actual network command gives
the same reply, table, and private ideal state. -/
theorem net_normalize (H : ProofInterface.Tables K A V) (x : RoleState P) (q : Network.Query P) :
    (ReceiverMachine.netStep P scheme tape zero x.1 q).run H x.2 =
      (ReceiverMachine.netStep P scheme tape zero (normalize P tape zero x).1 q).run H
        (normalize P tape zero x).2 := by
  unfold ReceiverMachine.netStep
  simp only [ReceiverMachine.Program.run_bind, sync_normalize, normalize_idempotent]

abbrev SessionCommand (P : Real.Primitives K) := Execution.Command (Ideal.Input P.Message) (Network.Query P)
abbrev SessionReply (P : Real.Primitives K) := Execution.Reply (Ideal.Output P.Message) (Network.Reply P)

/-- Role-program routing for the suffix after installing the proof packet.
The concrete correspondence verifies that this suffix keeps H fixed. -/
@[expose] def postRoute (H : ProofInterface.Tables K A V) (x : RoleState P) :
    SessionCommand P → SessionReply P × RoleState P
  | .honestParty i cmd => (.party none, if i = 0 then senderInput P x cmd else x)
  | .corruptParty _ _ => (.party none,x)
  | .network q =>
    let ((reply,role),_,ideal) := (ReceiverMachine.netStep P scheme tape zero x.1 q).run H x.2
    (.network reply,(role,ideal))

theorem postRoute_normalize (H : ProofInterface.Tables K A V) (x : RoleState P)
    (honest : x.2.corruptSender = false) (cmd : SessionCommand P) :
    Prod.map id (normalize P tape zero) (postRoute P tape zero scheme H (normalize P tape zero x) cmd) =
      Prod.map id (normalize P tape zero) (postRoute P tape zero scheme H x cmd) := by
  cases cmd with
  | honestParty index cmd =>
    fin_cases index
    · have same := normalize_sender P tape zero x cmd honest
      exact congrArg (fun y => ((.party none : SessionReply P),y)) same
    · change Prod.map id (normalize P tape zero)
        (postRoute P tape zero scheme H (normalize P tape zero x) (.honestParty 1 cmd)) =
          Prod.map id (normalize P tape zero) (postRoute P tape zero scheme H x (.honestParty 1 cmd))
      have h : (1 : Fin 2) ≠ 0 := by decide
      simp only [postRoute, h, ite_false, id_eq, Prod.map_apply, normalize_idempotent]
  | corruptParty index cmd =>
    simp only [postRoute, Prod.map_apply, id_eq, normalize_idempotent]
  | network q =>
    simp only [postRoute, ← net_normalize P tape zero scheme H x q]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
private theorem input_keeps_honest (i : Fin 2) (cmd : Ideal.Input P.Message) (s : Ideal.State P.Message) :
    (Ideal.inputStep i cmd s).2.corruptSender = s.corruptSender := by
  rcases s with ⟨corrupt,offer,choice,delivery⟩
  fin_cases i <;> cases cmd <;> cases offer <;> cases choice <;> cases delivery <;> cases corrupt <;> rfl

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
private theorem run_keeps_honest {X : Type} (p : Program K A V P.Message X)
    (H : ProofInterface.Tables K A V) (s : Ideal.State P.Message) :
    (p.run H s).2.2.corruptSender = s.corruptSender := by
  induction p generalizing H s with
  | done => rfl
  | mr _ after ih => exact ih _ H s
  | proof a after ih => exact ih (H.run a).1 (H.run a).2 s
  | choose b next ih => exact (ih H (Ideal.inputStep 1 (.choose b) s).2).trans (input_keeps_honest P 1 (.choose b) s)
  | release next ih =>
    exact (ih (Ideal.scheduleStep .release s).1 H (Ideal.scheduleStep .release s).2).trans
      (release_keeps_sender P s).2
  | poll next ih =>
    exact (ih (Ideal.inputStep 1 .poll s).1 H (Ideal.inputStep 1 .poll s).2).trans
      (input_keeps_honest P 1 .poll s)

theorem postRoute_keeps_honest (H : ProofInterface.Tables K A V) (x : RoleState P)
    (cmd : SessionCommand P) :
    (postRoute P tape zero scheme H x cmd).2.2.corruptSender = x.2.corruptSender := by
  cases cmd with
  | honestParty index cmd =>
    fin_cases index
    · exact input_keeps_honest P 0 cmd x.2
    · rfl
  | corruptParty index cmd => rfl
  | network q =>
    simp only [postRoute]
    have h := run_keeps_honest P (ReceiverMachine.netStep P scheme tape zero x.1 q) H x.2
    generalize (ReceiverMachine.netStep P scheme tape zero x.1 q).run H x.2 = r at *
    obtain ⟨⟨_,_⟩,_,_⟩ := r
    exact h

end EchoOT.NativeImplementation.Receiver
