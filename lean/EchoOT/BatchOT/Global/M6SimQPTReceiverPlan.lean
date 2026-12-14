import EchoOT.BatchOT.Global.M6SimQPTKeysWordAssembly

/-! # Exhaustive dispatch of the actual corrupt-receiver schedule -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability
open EchoOT.BatchOT EchoOT.BatchOTq Compact
open ReceiverRuntime (Memory Runtime Schedule)

variable {P : Params}

abbrev ReceiverResult (P : Params) := Option (FS.Message P) × Memory P

inductive ReceiverPlan (P : Params)
  | quiet (result : ReceiverResult P)
  | keys (K : P.Flight1) (inbox : Option (FS.Message P))
  | correction (f5 : P.Flight5) (inbox : Option (FS.Message P))

def ReceiverPlan.tag {P : Params} : ReceiverPlan P → Fin 3
  | .quiet _ => 0
  | .keys _ _ => 1
  | .correction _ _ => 2

def receiverMessagePlan (s : ReceiverCore.Memory P) (m : FS.Message P) (inbox : Option (FS.Message P)) :
    ReceiverPlan P :=
  match s.phase,m with
  | .wait1,.keys K => .keys K inbox
  | .wait5,.correction f5 => .correction f5 inbox
  | _,_ => .quiet (none,⟨{s with rOut := some (FS.ReceiverExchange.encode m)},inbox⟩)

def receiverPlan (q : Schedule P) (s : Memory P) : ReceiverPlan P :=
  match q with
  | .read i => .quiet ((if i = 0 then s.core.out.bind FS.ReceiverExchange.decode else s.inbox),s)
  | .deliver i =>
    if i = 0 then
      match s.inbox with
      | some m => receiverMessagePlan s.core m s.inbox
      | none => .quiet (none,s)
    else .quiet (none,s)
  | .inject i m =>
    if i = 1 then receiverMessagePlan s.core m (some m)
    else .quiet (none,s)

variable {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

def runReceiverPlan (sid : Sid) (encS : ProbComp P.EncCoins) (core : ReceiverCore.Memory P) :
    ReceiverPlan P → Runtime P Sid (ReceiverResult P)
  | .quiet r => pure r
  | .keys K inbox => (fun r => (r.1,⟨r.2,inbox⟩)) <$> sourceKeys sid encS core K
  | .correction f5 inbox => (fun r => (r.1,⟨r.2,inbox⟩)) <$> sourceCorrection sid core f5

theorem runReceiverMessagePlan_eq (sid : Sid) (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P)
    (m : FS.Message P) (inbox : Option (FS.Message P)) :
    runReceiverPlan sid encS s (receiverMessagePlan s m inbox) =
      (fun r => (r.1,⟨r.2,inbox⟩)) <$> sourceProcess sid encS s m := by
  cases h : s.phase <;> cases m <;> simp [runReceiverPlan,receiverMessagePlan,sourceProcess,h]

theorem receiver_plan_eq (sid : Sid) (encS : ProbComp P.EncCoins) (q : Schedule P) (s : Memory P) :
    ReceiverRuntime.step sid encS q s = runReceiverPlan sid encS s.core (receiverPlan q s) := by
  rw [receiver_schedule_source]
  cases q with
  | read => rfl
  | deliver i =>
    by_cases hi : i = 0 <;> cases h : s.inbox <;>
      simp only [sourceSchedule,receiverPlan,hi,h,ite_true,ite_false,runReceiverMessagePlan_eq] <;> rfl
  | inject i m =>
    by_cases hi : i = 1 <;>
      simp only [sourceSchedule,receiverPlan,hi,ite_true,ite_false,runReceiverMessagePlan_eq] <;> rfl

end EchoOT.BatchOT.Global.M6SimQPT
