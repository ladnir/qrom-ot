import EchoOT.BatchOT.Global.M6SimQPTReceiverPlan

/-! # The receiver dispatch tag uses only phase, command and message tags -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPT

open EchoOT.BatchOT EchoOT.BatchOTq Compact
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def messageTag : FS.Message P → Fin 3
  | .keys _ => 1
  | .correction _ => 2
  | _ => 0

def phaseTag : Receiver.Sim.SPhase P → Fin 3
  | .wait1 => 1
  | .wait5 => 2
  | _ => 0

def requestTag : ReceiverRuntime.Schedule P → Fin 3 × Fin 3
  | .deliver i => (if i = 0 then 1 else 0,0)
  | .inject i m => (if i = 1 then 2 else 0,messageTag m)
  | .read _ => (0,0)

def dispatchTag (phase inbox : Fin 3) (request : Fin 3 × Fin 3) : Fin 3 :=
  let message := if request.1 = 1 then inbox else if request.1 = 2 then request.2 else 0
  if phase = message then message else 0

theorem receiverMessagePlan_tag (s : ReceiverCore.Memory P) (m : FS.Message P) (inbox) :
    (receiverMessagePlan s m inbox).tag = dispatchTag (phaseTag s.phase) 0 (2,messageTag m) := by
  cases h : s.phase <;> cases m <;> simp only [receiverMessagePlan,h] <;> rfl

theorem receiverPlan_tag (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    (receiverPlan q s).tag =
      dispatchTag (phaseTag s.core.phase) (s.inbox.elim 0 messageTag) (requestTag q) := by
  cases q with
  | read => cases s.core.phase <;> rfl
  | deliver i =>
    fin_cases i <;> rcases h : s.inbox with _ | m
    · simp only [receiverPlan, h]
      cases s.core.phase <;> rfl
    · simp [receiverPlan,requestTag,h,receiverMessagePlan_tag,dispatchTag]
    · cases s.core.phase <;> rfl
    · cases s.core.phase <;> rfl
  | inject i m =>
    fin_cases i
    · cases s.core.phase <;> rfl
    · simp [receiverPlan,requestTag,receiverMessagePlan_tag,dispatchTag]

theorem receiverPlan_tag_ppt {α : Type} {i : α ↪ List Bool}
    {P : α → Params} {q : (a : α) → ReceiverRuntime.Schedule (P a)}
    {s : (a : α) → ReceiverRuntime.Memory (P a)}
    (hp : ComputableInPolyTime (fun a => phaseTag (s a).core.phase) i (encFinite (Fin 3)))
    (hi : ComputableInPolyTime (fun a => (s a).inbox.elim 0 messageTag) i (encFinite (Fin 3)))
    (hq : ComputableInPolyTime (fun a => requestTag (q a)) i (encFinite (Fin 3 × Fin 3))) :
    ComputableInPolyTime (fun a => (receiverPlan (q a) (s a)).tag) i (encFinite (Fin 3)) := by
  have hd := ComputableInPolyTime.of_finite
    (encIn := encProd (encFinite (Fin 3)) (encProd (encFinite (Fin 3)) (encFinite (Fin 3 × Fin 3))))
    (encOut := encFinite (Fin 3)) (fun p : Fin 3 × Fin 3 × (Fin 3 × Fin 3) => dispatchTag p.1 p.2.1 p.2.2)
  exact (hd.comp (hp.prod (hi.prod hq))).of_enc_eq fun a => congrArg (encFinite (Fin 3)) (receiverPlan_tag _ _)

end EchoOT.BatchOT.Global.M6SimQPT
