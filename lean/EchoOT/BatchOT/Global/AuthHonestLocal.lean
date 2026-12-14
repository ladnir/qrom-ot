import EchoOT.BatchOT.Global.AuthHonestLegacy
import EchoOT.BatchOT.Global.OTSampleCaller
import EchoOT.BatchOT.Global.ReceiverInitializers
import EchoOT.BatchOT.Global.PassiveLocalRun
import EchoOT.BatchOT.Global.PassiveInit

/-! # Both authenticated endpoints use the same four-port reduction caller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace EchoOT.BatchOT.Global.AuthHonestLocal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Rows Programmable AuthReceiverReplay
open AuthReceiverReplayCaller (narrow run_narrow)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev replayProgram {α : Type} (sid : Sid) (k : ℕ)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α) :=
  narrow k (((machine (L := ReplayL P k) (R := AuthenticatedReal.ReplayReply P) sid).host W).link Y)

abbrev replayAdvice (ρ : DeviceState (Wires.card W) Ref Unit) :=
  zeroExtend ρ (A P Sid + B P)

set_option maxHeartbeats 1800000 in
/-- The same compiled public caller reaches the checked real local experiment.
The target bank is drawn independently of the foreign bank inside the caller. -/
theorem real_local {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2))
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (hY : Y.QueriesSatisfy (AuthReceiverReplayMatch.permitted sid C))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (AuthenticatedReal.stock sid encS keyS k C).run Y ρ =
      (OTReal.localReal encS keyS k C).run (OTSampleCaller.caller sid (replayProgram sid k Y))
        (ReceiverWide.prepare (replayAdvice (P := P) (Sid := Sid) ρ)) := by
  rw [AuthenticatedReal.stock_replay _ _ _ _ _ _ hY, OTSampleCaller.run]
  simp only [AuthenticatedReal.replayInit, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [ReceiverSessionLaw.resample sid]
  apply congrArg (PMF.bind _)
  funext base
  rw [QMachine.run_eq_closedCall]
  have hi : (OTReal.localReal encS keyS k C).init.eval =
      (FS.ReceiverExchange.real encS keyS k).init.eval := rfl
  rw [hi, ReceiverInitializers.real_init]
  apply congrArg (PMF.bind _)
  funext t
  simp only [Function.update_self]
  apply congrArg (PMF.bind _)
  funext r
  apply congrArg (PMF.bind _)
  funext c
  rw [← AuthenticatedReal.legacyStep_lift, ← run_narrow]
  exact AuthenticatedReal.legacy_run sid encS keyS k C (replayProgram sid k Y)
    (ReceiverFSFaithful.initialState t r c) (Function.update base sid t) base
    (fun i hi' => Function.update_of_ne hi' _ _) (replayAdvice (P := P) (Sid := Sid) ρ)


set_option maxHeartbeats 2000000 in
/-- The native honest ideal endpoint has the audited passive local law against
the same compiled caller as the native real endpoint. -/
theorem ideal_local {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (hY : Y.QueriesSatisfy (AuthReceiverReplayMatch.permitted sid ∅))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (AuthenticatedHonest.stock sid encS H k).run Y ρ =
      (PassiveView.raw encS H k).run (OTSampleCaller.caller sid (replayProgram sid k Y))
        (ReceiverWide.prepare (replayAdvice (P := P) (Sid := Sid) ρ)) := by
  rw [AuthenticatedHonest.stock_replay _ _ _ _ _ hY, OTSampleCaller.run]
  simp only [AuthenticatedHonest.replayInit, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [ReceiverSessionLaw.resample sid]
  apply congrArg (PMF.bind _)
  funext base
  let V := replayProgram sid k Y
  let d := replayAdvice (P := P) (Sid := Sid) ρ
  let f (T : FixedTables.Tables P) (v : Compact.PassiveView P) :=
    (ProbOracleComp.runWith (PassiveFlat.act T) (ReceiverPublicCaller.caller sid base V)
      (((⟨v,.keys⟩ : PassiveRuntime.Active P),{}),ReceiverWide.prepare d)).map Prod.fst
  have mid := PassiveView.joint_law encS H f
  refine Eq.trans ?_ (mid.trans ?_)
  · apply congrArg (PMF.bind _)
    funext T
    apply congrArg (PMF.bind _)
    funext c
    rw [← AuthenticatedHonest.legacyStep_lift, ← run_narrow]
    rw [AuthenticatedHonest.legacy_run sid k V]
    let ghost : FS.State P := (FS.protocol P encS (pure P.keyLaw.support_nonempty.choose) k ∅).init.eval.support_nonempty.choose
    have hw := PassiveWide.fixed_run sid base T ghost V
      (PassiveFlat.canonical H T c,{}) d
    simpa only [AuthenticatedHonest.oldInitial, PassiveFlat.prepare, Function.update_self, f,
      PassiveFlat.canonical] using hw
  · rw [QMachine.run_eq_closedCall, PassiveView.raw_init]
    apply congrArg (PMF.bind _)
    funext T
    apply congrArg (PMF.bind _)
    funext c
    exact (PassiveLocal.fixed_run encS H k (ReceiverPublicCaller.caller sid base V)
      (ReceiverWide.prepare d) T (PassiveView.view H c T c.ρ)).symm

open AuthenticatedAbsorb
open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

abbrev Env (sid : Sid) (C : Finset (Fin 2)) := AuthReceiverReplayCaller.ScopedCaller P sid C AQ AR LA

/-- The authenticated real execution under any corruption set reaches the
four-port real endpoint against the compiled absorbed environment. -/
theorem real_exec_local (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (C : Finset (Fin 2)) (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : Env sid C)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (AuthenticatedLayout.nativeSetup P Sid)
        (AuthenticatedReal.protocol sid encS keyS) A C Z k z =
      (OTReal.localReal encS keyS k C).run
        (OTSampleCaller.caller sid (AuthReceiverReplayCaller.environment sid C A Z k z))
        (ReceiverWide.prepare ((AuthReceiverReplayCaller.environment sid C A Z).init k z)) := by
  rw [exec_eq_dummy (AuthenticatedLayout.nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)]
  change (AuthenticatedReal.stock sid encS keyS k C).run
    (Quantum.GlobalPort.bindEnv (outside (held sid 2) Position.party C)
      (scopedJoint A C Z) k z) ((joint A C Z).init k z) = _
  rw [bindEnv_scopedJoint A C Z k z]
  exact real_local sid encS keyS k C _ (AuthReceiverReplayCaller.joint_permitted sid C A Z k z) _

/-- The absorbed honest simulator reaches the checked passive ideal endpoint
against the very same compiled environment. -/
theorem ideal_exec_local (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : Env sid ∅)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (AuthenticatedLayout.nativeSetup P Sid) (AuthenticatedForward.protocol sid)
        (compSim A (AuthenticatedHonest.simulator sid encS H)) ∅ Z k z =
      (PassiveView.raw encS H k).run
        (OTSampleCaller.caller sid (AuthReceiverReplayCaller.environment sid ∅ A Z k z))
        (ReceiverWide.prepare ((AuthReceiverReplayCaller.environment sid ∅ A Z).init k z)) := by
  rw [AuthenticatedAbsorb.exec_compSim]
  change (AuthenticatedHonest.stock sid encS H k).run
    (Quantum.GlobalPort.bindEnv (outside (held sid 2) Position.party ∅)
      (scopedJoint A ∅ Z) k z) ((joint A ∅ Z).init k z) = _
  rw [bindEnv_scopedJoint A ∅ Z k z]
  exact ideal_local sid encS H k _ (AuthReceiverReplayCaller.joint_permitted sid ∅ A Z k z) _

end EchoOT.BatchOT.Global.AuthHonestLocal
