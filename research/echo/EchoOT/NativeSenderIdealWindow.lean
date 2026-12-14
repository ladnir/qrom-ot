module

public import EchoOT.NativeSenderIdealDelay
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderReceipt
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeCutMap
import all EchoOT.LocalUC
import all EchoOT.Execution

/-!
# The native interval before the simulator can first synchronize

On a distinct first-flight pair the receiver output remains empty.
Until the environment yields, this interval retains the actual
controller, mailbox, remaining clocks and query state. None of its
classical replies depends on the pending addresses.
-/

public section

namespace EchoOT.NativeSenderIdealTiming

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler HonestSimulation
open NativeReplaySharedActivation NativeReplayTimeline NativeSenderReceipt

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i)

@[expose] def handoffRequest (sideLeft : ℕ) : Request → Bool
  | .environment (.send _) => sideLeft != 0
  | .side _ => true
  | _ => false

def beforeHandoff (s : Cursor O i Unit) (q : Request) : Bool := handoffRequest s.sideLeft q

/-- Sending a message to an inactive side consumes the environment's
activation and leaves no synchronization point for the simulator. -/
@[simp] theorem handoffRequest_inactive (w : Word) :
    handoffRequest 0 (.environment (.send w)) = false := rfl

def shortCommand : Route (U := Unit) (endpoint I i pub) :=
  fun _ _ => (.party none, ())

def handoffEndpoint : Endpoint O i Unit :=
  withRoute (endpoint I i pub) (shortCommand I i pub)

def handoffStart (s : Snapshot (SenderBeforeChoice.Short I i pub)) : Snapshot Unit :=
  ⟨(),s.next,.reply [],s.envLeft - 1,s.sideLeft⟩

private theorem beforeHandoff_command (r : Cursor O i Unit) (q : Request)
    (cmd : Execution.Command (endpoint I i pub).In (endpoint I i pub).NetQ)
    (off : beforeHandoff i r q = false) (decoded : NativeCutMap.decoded (endpoint I i pub) q = some cmd) :
    ∃ j x, cmd = .honestParty j x := by
  cases q with
  | side _ => cases off
  | environment a =>
    cases a with
    | party j w =>
      cases h : (I.partyInput i pub).decode w with
      | none => simp [NativeCutMap.decoded,endpoint,h] at decoded
      | some x =>
        simp only [NativeCutMap.decoded,endpoint,h,Option.map_some] at decoded
        exact ⟨j,x,(Option.some.inj decoded).symm⟩
    | output | send | invalid => contradiction

set_option backward.isDefEq.respectTransparency false in
theorem first_handoff_native (Z Adv : Controller O) {R : Type} [Fintype R] (G : O.Table i)
    (s : Snapshot (SenderBeforeChoice.Short I i pub)) (t : Real.Branches (I.K i)) (fuel : ℕ) :
    let first := firstSnapshot I i pub s t
    let fixed : Unit → Short I i pub := fun _ => first.endpoint
    NativeReplay.run (R := R) Z Adv (endpoint I i pub) (I.publicWord i {0} pub)
        (fun c q => beforeHandoff i (cursorMap (fun _ => ()) c) q) fuel (first.restore G) =
      NativeCutMap.map (NativeCutMap.leafMap fixed)
        (NativeReplay.run Z Adv (handoffEndpoint I i pub) (I.publicWord i {0} pub)
          (beforeHandoff i) fuel ((handoffStart I i pub s).restore G)) := by
  let first := firstSnapshot I i pub s t
  let fixed : Unit → Short I i pub := fun _ => first.endpoint
  let M := endpoint I i pub
  let U := (handoffStart I i pub s).restore G
  change NativeReplay.run Z Adv M _ _ _ (cursorMap fixed U) = _
  apply NativeCutMap.run_map M (shortCommand I i pub) fixed Z Adv
  · intro r q
    cases q <;> rfl
  · intro r q off cmd decoded
    obtain ⟨j,x,rfl⟩ := beforeHandoff_command I i pub r q cmd off decoded
    change route (P := Base I i pub) first.endpoint (.honestParty j x) = _
    have empty : first.endpoint.output = none := rfl
    change Execution.route ({0} : Finset (Fin 2)) _ _ first.endpoint (.honestParty j x) = _
    by_cases corrupt : j ∈ ({0} : Finset (Fin 2))
    · simp [Execution.route,corrupt,shortCommand,fixed]
    · have honest : j = 1 := by fin_cases j <;> simp_all
      subst j
      cases x <;> simp [Execution.route,NativeSenderReceipt.party,shortCommand,fixed,empty,show (1 : Fin 2) ≠ 0 by decide]
      rfl

end EchoOT.NativeSenderIdealTiming
