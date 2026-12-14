import QromOT.Efficiency.Simulator.Explicit.Passive
import QromOT.Efficiency.Simulator.Explicit.Sender
import QromOT.Efficiency.Simulator.Link.LowerExec

/-! # Native simulator controller with explicit fallback values -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedReceiver SessionRouting

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
    [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

def receiverCore (sid : Sid) (encS : ProbComp P.EncCoins) (d : Defaults P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg k := (AuthenticatedReceiver.core sid encS).Reg k
  machine k C := {
    State := ReceiverRuntime.Memory P
    init := ((AuthenticatedReceiver.core sid encS).machine k C).init
    handle
      | .inl _ => fun m => pure (.inl none,m)
      | .inr q => fun m => (fun (r,m') => (.inr r,m')) <$>
        ProbOracleComp.simulate (AuthenticatedForward.redirect sid C) (receiverSchedule d sid encS q m) }

def senderCore (sid : Sid) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (d : Defaults P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg k := (AuthSender.core sid keyS cfg).Reg k
  machine k C := {
    State := SenderRuntime.Memory P
    init := ((AuthSender.core sid keyS cfg).machine k C).init
    handle
      | .inl _ => fun m => pure (.inl none,m)
      | .inr q => fun m => (fun (r,m') => (.inr r,m')) <$>
        ProbOracleComp.simulate (AuthSender.redirect sid C) (senderSchedule d sid cfg q m) }

def passiveCore (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : Receiver.Rows.RowHiding P) (d : Defaults P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg k := (AuthenticatedHonest.simulator sid encS H).Reg k
  machine k C := {
    State := PassiveRuntime.Memory H
    init := ((AuthenticatedHonest.simulator sid encS H).machine k C).init
    handle
      | .inl _ => fun m => pure (.inl none,m)
      | .inr q => fun m => (fun (r,m') => (.inr r,m')) <$>
        ProbOracleComp.simulate (AuthenticatedHonest.physical sid C) (passiveSchedule d H q m) }

def rawController (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (d : Defaults P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg _ := ReceiverRuntime.Reg P Sid
  machine k C :=
    if C = ∅ then (passiveCore sid encS H d).machine k C
    else if C = {0} then (senderCore sid keyS cfg d).machine k C
    else if C = {1} then (receiverCore sid encS d).machine k C
    else (AuthenticatedBoth.relay sid).machine k C

def controller (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (d : Defaults P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) :=
  CertifiedSimLowerExec.lowerScoped (rawController sid encS keyS cfg H d)

theorem rawController_chosen (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) :
    rawController sid encS keyS cfg H chosenDefaults = CertifiedSimBudget.controller sid encS keyS cfg H := by
  simp only [rawController, CertifiedSimBudget.controller, passiveCore, senderCore, receiverCore,
    passiveSchedule_chosen, senderSchedule_chosen, receiverSchedule_chosen,
    AuthenticatedHonest.simulator, AuthSender.core, AuthenticatedReceiver.core,
    AuthenticatedForward.simulator, StateT.run]
  rfl
end QromOT.BatchOT.Global.SimQPTExplicit
