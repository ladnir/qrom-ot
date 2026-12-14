module

public import EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeReplayScheduler
import all EchoOT.LocalUC

/-! The endpoint stays in its current receive phase until the cut is consumed. -/

public section

namespace EchoOT.NativeSenderReceipt

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplaySharedActivation NativeReplayTimeline

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)

set_option backward.isDefEq.respectTransparency false in
private theorem progress_phase (G : O.Table i) (s : Snapshot (Short I i pub)) (q : Request)
    (t : Snapshot (Short I i pub)) (progress : q.route (endpoint I i pub) (s.restore G) = .resume (t.restore G)) :
    t.endpoint.phase = s.endpoint.phase := by
  have routeEq (cmd : Execution.Command (endpoint I i pub).In (endpoint I i pub).NetQ) :
      ((endpoint I i pub).route s.endpoint cmd).2.phase = s.endpoint.phase :=
    route_phase s.endpoint cmd
  let phaseOf (res : Progress O i (Short I i pub)) : Phase (I.K i) :=
    match res with
    | .done _ => s.endpoint.phase
    | .resume u => u.endpoint.phase
  cases q with
  | environment a =>
    cases a with
    | output bit => simp [Request.route,envStep] at progress
    | send | invalid => simpa [Request.route,envStep,acknowledge,Snapshot.restore] using
          (congrArg phaseOf progress.symm)
    | party j w =>
      cases hd : (I.partyInput i pub).decode w with
      | none => simpa [Request.route,envStep,routeWord,endpoint,hd,acknowledge,Snapshot.restore] using
          (congrArg phaseOf progress.symm)
      | some x =>
        have agree := congrArg phaseOf progress.symm
        calc
          _ = ((endpoint I i pub).route s.endpoint (.honestParty j x)).2.phase := by
            simpa only [Request.route,envStep,routeWord,show (endpoint I i pub).partyInput.decode w = some x from hd,
              call,acknowledge,Snapshot.restore] using agree
          _ = _ := routeEq (.honestParty j x)
  | side a =>
    have agree := congrArg phaseOf progress.symm
    cases a with
    | send | halt | invalid | program =>
      simpa [Request.route,sideStep,acknowledge,endpoint,Snapshot.restore] using agree
    | party j w =>
      cases hd : (I.partyInput i pub).decode w with
      | none => simpa [Request.route,sideStep,routeWord,endpoint,hd,acknowledge,Snapshot.restore] using agree
      | some x =>
        calc
          _ = ((endpoint I i pub).route s.endpoint (.corruptParty j x)).2.phase := by
            simpa only [Request.route,sideStep,routeWord,show (endpoint I i pub).partyInput.decode w = some x from hd,
              call,acknowledge,Snapshot.restore] using agree
          _ = _ := routeEq (.corruptParty j x)
    | schedule w =>
      cases hd : (I.realQuery i pub).decode w with
      | none => simpa [Request.route,sideStep,endpoint,hd,acknowledge,Snapshot.restore] using agree
      | some x =>
        calc
          _ = ((endpoint I i pub).route s.endpoint (.network x)).2.phase := by
            simpa only [Request.route,sideStep,show (endpoint I i pub).networkQuery.decode w = some x from hd,
              call,acknowledge,Snapshot.restore] using agree
          _ = _ := routeEq (.network x)

theorem dispatch_phase (G : O.Table i) (s : Snapshot (Short I i pub)) (q : Request)
    (t : Snapshot (Short I i pub)) (progress : dispatch (endpoint I i pub) s q = .inr t) :
    t.endpoint.phase = s.endpoint.phase := by
  have eq := dispatch_native (endpoint I i pub) rfl G s q
  rw [progress] at eq
  exact progress_phase I i pub G s q t eq

def samePhase (s : Snapshot (Short I i pub)) : Result (Short I i pub) → Prop
  | .pending t _ => t.endpoint.phase = s.endpoint.phase
  | _ => True

variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
variable (Z A : Controller O) (room : Room Z A i W)

theorem run_phase (G : O.Table i) (fuel : ℕ) (s : Snapshot (Short I i pub)) :
    (NativeReplayScheduler.run (R := R) (endpoint I i pub) fits Z A (I.publicWord i {0} pub)
      room (stopped I i pub) fuel s).every (samePhase I i pub s) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    let M := endpoint I i pub
    let go := NativeReplayScheduler.run (R := R) M fits Z A (I.publicWord i {0} pub)
      room (stopped I i pub) fuel
    have routed (q : Request) : (NativeReplayScheduler.route M fits (stopped I i pub) s q go).every
        (samePhase I i pub s) := by
      unfold NativeReplayScheduler.route
      split
      · rfl
      · cases h : dispatch M s q with
        | inl b => trivial
        | inr t =>
          apply Script.every_mono _ (ih t)
          intro r valid
          cases r with
          | output | exhausted => trivial
          | pending u q => exact valid.trans (dispatch_phase I i pub G s _ t h)
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [NativeReplayScheduler.run,owner,clock,Script.every,samePhase]
      · simp only [NativeReplayScheduler.run,owner,clock,↓reduceIte]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _)
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [NativeReplayScheduler.run,owner,clock,↓reduceIte]
        exact ih {s with next := .environment, mail := .inactive, sideLeft := 0}
      · simp only [NativeReplayScheduler.run,owner,clock,↓reduceIte,Script.every]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _)

theorem pending_status (G : O.Table i) (fuel : ℕ) (start s : Snapshot (Short I i pub))
    (q : Request) {budget : ℕ} (h : NativeReplayFlatten.History (LocalUC.Bits W) budget)
    (observed :
      (NativeReplayFlatten.state (Script.control (fun _ : Fin W => false))
        (NativeReplayScheduler.run (R := R) (endpoint I i pub) fits Z A (I.publicWord i {0} pub)
          room (stopped I i pub) fuel start) h).result = some (.pending s q)) :
    s.endpoint.phase = start.endpoint.phase ∧
      (pending I i pub s q).isSome ∧ s.envLeft ≤ start.envLeft ∧ s.sideLeft ≤ start.sideLeft := by
  let run := NativeReplayScheduler.run (R := R) (endpoint I i pub) fits Z A (I.publicWord i {0} pub)
    room (stopped I i pub) fuel start
  exact ⟨Script.every_result (samePhase I i pub start) run _ (run_phase I i pub fits Z A room G fuel start)
      h (.pending s q) observed,
    Script.every_result (Result.valid (stopped I i pub) start) run _
      (NativeReplayScheduler.run_valid (endpoint I i pub) fits Z A (I.publicWord i {0} pub) room rfl
        (stopped I i pub) fuel start) h (.pending s q) observed⟩

end EchoOT.NativeSenderReceipt
