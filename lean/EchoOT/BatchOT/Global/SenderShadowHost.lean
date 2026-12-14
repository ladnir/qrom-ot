import EchoOT.BatchOT.Global.SenderSchedulePhysical
import EchoOT.BatchOT.Global.ReceiverIdealExecution

/-! # The eager public gate on the scheduled sender simulator -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderShadowHost
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderActivations SenderIdealHost SenderSchedule
open SenderRuntimeHybrid (Draw keys StockReg StockState core stop)
open SenderSchedulePhysical (pre post current)
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
local notation "size" => addressBits P Sid + answerBits P

abbrev Stock (P : Params) (Sid : Type) [Session Sid] :=
  StockState P Sid × Option (SessionRouting.Word (addressBits P Sid) → SessionRouting.Word (answerBits P))

abbrev machine (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (init : ProbComp (Stock P Sid)) :=
  ReceiverActivation.machine (core sid keyS cfg κ) (layout P Sid) Prod.snd stop init

def gate (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) :=
  answer (layout P Sid) (post sid d n)

def overlayGate (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (b : Bool) :=
  if b then some (gate sid d n) else none

def lift (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) (s : Memory P) (ot : BatchState P) : Stock P Sid :=
  (((s,ot),current sid d n (before s)),overlayGate sid d n (before s))

theorem network_call (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (init : ProbComp (Stock P Sid)) (q : Schedule P) (e : Empty ↪ W) (s : Memory P) (ot : BatchState P)
    (g : State P Sid) (old : Option (SessionRouting.Word (addressBits P Sid) → SessionRouting.Word (answerBits P)))
    (ρ : Device P Sid W Ref) :
    QMachine.closedCall (machine sid keyS cfg κ init) W Ref (.inr ⟨.inl (.inr q),e⟩)
      ((((s,ot),g),old),ρ) =
      (evalRuntime sid κ e (SenderRuntime.step sid cfg q s) ot g ρ).map fun (((v,m),ot',g'),ρ') =>
        (v,(((m,ot'),g'),if SenderRuntimeHybrid.trigger q then none else old),ρ') := by
  let M := machine sid keyS cfg κ init
  let st : StockState P Sid := ((s,ot),g)
  let upd := fun r : Option (FS.Message P) × StockState P Sid =>
    (r.1,(r.2,if SenderRuntimeHybrid.trigger q then none else old))
  have h : ((M.handle (.inl (.inr q))).run (st,old)) =
      upd <$> (((SenderRuntimeHybrid.stock sid keyS cfg κ).handle (.inl (.inr q))).run st) := rfl
  have hc : QMachine.closedCall M W Ref (.inr ⟨.inl (.inr q),e⟩) ((st,old),ρ) =
      (QMachine.closedCall (SenderRuntimeHybrid.stock sid keyS cfg κ) W Ref (.inr ⟨.inl (.inr q),e⟩) (st,ρ)).map
        (fun (r,s',ρ') => (r,(s',if SenderRuntimeHybrid.trigger q then none else old),ρ')) := by
    rw [QMachine.closedCall_inr, QMachine.closedCall_inr, h, ProbOracleComp.simulate_map,
      ProbOracleComp.runWith_map,PMF.map_comp,PMF.map_comp]
    rfl
  rw [hc,SenderIdealHost.stock_closed,PMF.map_comp]
  rfl

theorem network (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (init : ProbComp (Stock P Sid)) (d : Draw P Sid) (n : FirstNonce P) (q : Schedule P) (e : Empty ↪ W)
    (s : Memory P) (ot : BatchState P) (ρ : OuterDevice W Ref) (hn : s.n = n) (hk : s.k = d.k) :
    QMachine.closedCall (machine sid keyS cfg κ init) W Ref (.inr ⟨.inl (.inr q),e⟩)
      (lift sid d n s ot,zeroExtend ρ size) =
      (schedule cfg ((post sid d n).tables sid) s ot q).eval.map fun r =>
        (r.1.1,lift sid d n r.1.2 r.2,zeroExtend ρ size) := by
  unfold lift
  rw [network_call,SenderSchedulePhysical.step sid κ e d n cfg s ot q ρ hn hk,PMF.map_comp]
  unfold PMF.map
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hb := (schedule_tape cfg _ _ _ _ r hr).2.2
  dsimp only [Function.comp_apply]
  rw [hb]
  cases before s <;> cases SenderRuntimeHybrid.trigger q <;> rfl

end EchoOT.BatchOT.Global.SenderShadowHost
