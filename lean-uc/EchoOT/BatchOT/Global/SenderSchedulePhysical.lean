import EchoOT.BatchOT.Global.SenderSchedule

/-! # Eager-shadow schedule on the actual ideal OT endpoint -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderSchedulePhysical
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderActivations SenderIdealHost SenderSchedule
open SenderRuntimeHybrid (Draw keys)
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
local notation "size" => addressBits P Sid + answerBits P

def pre (d : Draw P Sid) : State P Sid := {tables := d.bank}
def post (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) :=
  SenderNonceEnergy.installed (pre d) sid n (keys sid d n)
def current (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (b : Bool) :=
  if b then pre d else post sid d n

/-- Physical scheduling and the projected finite sampler agree for every
activation. The hidden tape is independent of the outer entangled device. -/
theorem step (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (d : Draw P Sid) (n : FirstNonce P)
    (cfg : SimConfig P) (s : Memory P) (ot : BatchState P) (q : Schedule P)
    (ρ : OuterDevice W Ref) (hn : s.n = n) (hk : s.k = d.k) :
    let t := (post sid d n).tables sid
    let g := current sid d n (before s)
    evalRuntime sid κ e (SenderRuntime.step sid cfg q s) ot g (zeroExtend ρ size) =
      (schedule cfg t s ot q).eval.map (fun r =>
        ((r.1,r.2,current sid d n (before s && !SenderRuntimeHybrid.trigger q)),zeroExtend ρ size)) := by
  dsimp only
  cases q with
  | read i =>
    simp [SenderRuntime.step,schedule,SenderRuntimeHybrid.trigger,evalRuntime_pure,ProbComp.eval_pure]
  | inject i m =>
    by_cases hi : i = 0
    · cases hp : s.phase with
      | start => simp [SenderRuntime.step,SenderRuntime.recv,SenderRecvLaw.recv,schedule,hi,hp,
          before,SenderRuntimeHybrid.trigger,evalRuntime_pure,ProbComp.eval_pure]
      | checking d' =>
        simpa [SenderRuntime.step,schedule,hi,before,hp,current,SenderRuntimeHybrid.trigger]
          using SenderRecvLaw.physical sid κ e (post sid d n) ρ cfg {s with fromSender := some m} ot m
      | waiting f =>
        simpa [SenderRuntime.step,schedule,hi,before,hp,current,SenderRuntimeHybrid.trigger]
          using SenderRecvLaw.physical sid κ e (post sid d n) ρ cfg {s with fromSender := some m} ot m
      | done =>
        simpa [SenderRuntime.step,schedule,hi,before,hp,current,SenderRuntimeHybrid.trigger]
          using SenderRecvLaw.physical sid κ e (post sid d n) ρ cfg {s with fromSender := some m} ot m
    · simp [SenderRuntime.step,schedule,hi,SenderRuntimeHybrid.trigger,evalRuntime_pure,ProbComp.eval_pure]
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : s.phase with
      | start =>
        simp only [SenderRuntime.step,schedule,hi,ite_true,hp,before,SenderRuntimeHybrid.trigger,
          decide_true,Bool.not_true,Bool.true_and,current,Bool.false_eq_true,ite_false,ProbComp.eval_pure,PMF.pure_map]
        have h := first_eval sid κ e ot (pre d) ρ s rfl rfl
        simpa only [post,keys,pre,hn,hk,updateKeys] using h
      | checking d' =>
        cases hm : s.fromSender <;>
          simp only [SenderRuntime.step,schedule,hi,ite_true,hp,hm,before,SenderRuntimeHybrid.trigger,
            decide_true,Bool.not_true,Bool.false_and,current,Bool.false_eq_true,ite_false,ProbComp.eval_pure,PMF.pure_map]
        · exact evalRuntime_pure _ _ _ _ _ _ _
        · exact SenderRecvLaw.physical _ _ _ _ _ _ _ _ _
      | waiting fin =>
        cases hm : s.fromSender <;>
          simp only [SenderRuntime.step,schedule,hi,ite_true,hp,hm,before,SenderRuntimeHybrid.trigger,
            decide_true,Bool.not_true,Bool.false_and,current,Bool.false_eq_true,ite_false,ProbComp.eval_pure,PMF.pure_map]
        · exact evalRuntime_pure _ _ _ _ _ _ _
        · exact SenderRecvLaw.physical _ _ _ _ _ _ _ _ _
      | done =>
        cases hm : s.fromSender <;>
          simp only [SenderRuntime.step,schedule,hi,ite_true,hp,hm,before,SenderRuntimeHybrid.trigger,
            decide_true,Bool.not_true,Bool.false_and,current,Bool.false_eq_true,ite_false,ProbComp.eval_pure,PMF.pure_map]
        · exact evalRuntime_pure _ _ _ _ _ _ _
        · exact SenderRecvLaw.physical _ _ _ _ _ _ _ _ _
    · simp [SenderRuntime.step,schedule,hi,SenderRuntimeHybrid.trigger,evalRuntime_pure,ProbComp.eval_pure]

end EchoOT.BatchOT.Global.SenderSchedulePhysical
