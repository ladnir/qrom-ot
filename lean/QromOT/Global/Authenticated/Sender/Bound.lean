import QromOT.Global.Authenticated.Sender.Historical
import QromOT.Global.Authenticated.Honest.Local
import QromOT.Global.Security.SenderUC

/-! Per-context corrupt-sender bound for the native authenticated endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace QromOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq Compact CorruptSender AuthenticatedLayout
open AuthenticatedAbsorb AuthReceiverReplayCaller
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem ideal_exec_historical (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (simulator s keyS cfg A) {0} Z k z =
    SetupPorts.exec (GlobalLayout.canonicalSetup P Sid)
        (OTEndpoint.endpoint (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) s)
        (SenderRuntime.simulator s keyS cfg) {0} (environment s {0} A Z) k z := by
  have hs := exec_compSim A (core s keyS cfg) (nativeSetup P Sid) (AuthenticatedForward.protocol s) {0} Z k z
  rw [simulator, hs]
  change (stock s keyS cfg k).run
    (Quantum.GlobalPort.bindEnv (outside (held s 2) Position.party {0})
      (scopedJoint A {0} Z) k z) ((joint A {0} Z).init k z) = _
  rw [bindEnv_scopedJoint A {0} Z k z, stock_replay, ← historical_run]
  symm
  exact ReceiverActivation.publicView_run (SenderRuntimeHybrid.stock s keyS cfg k)
    (environment s {0} A Z k z) ((environment s {0} A Z).init k z)

variable [Nonempty P.RowPub] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The key test includes compiled foreign writes and the caller's original advice. -/
def keyTest (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg k := ReceiverWide.Register P ((environment s {0} A Z).Reg k)
  wires _ := inferInstance
  init k z := ReceiverWide.prepare ((environment s {0} A Z).init k z)
  prog k z := FS.keyProgram encS keyS k
    (ProbOracleComp.simulate FS.senderCall (OTSampleCaller.caller s (environment s {0} A Z k z)))

theorem keyTest_one_read (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (keyTest s encS keyS A Z k z) 1 :=
  FS.keyProgram_oneRead encS keyS k _

/-- Corrupt-sender comparison for the native authenticated endpoints. -/
theorem per_context (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : OTSecurity.Assumptions encS keyS cfg H p)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) (Q : ℕ)
    (hq : OracleComp.IsCostBounded (portCost AuthReceiverReplay.outputCost)
      (environment s {0} A Z k z) Q) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol s encS keyS)
        A {0} Z k z) true).toReal -
      ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (simulator s keyS cfg A) {0} Z k z) true).toReal| ≤
    ((Sender.KeyGame P keyS).adv (keyTest s encS keyS A Z) k z : ℝ) +
      OTSecurity.senderLoss Q p + OTSecurity.firstLoss P Q := by
  rw [AuthHonestLocal.real_exec_local, ideal_exec_historical]
  let E := environment s {0} A Z
  have price : @ReceiverPublicCaller.price P = AuthReceiverReplay.outputCost := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  have cost : @ReceiverActivation.cost ((Fin 2 × BatchInput P) ⊕ Schedule P) =
      AuthReceiverReplay.outputCost := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  have hlocal := OTLocalSender.flat h.sound.pad_two encS keyS k cfg h.rows h.solve h.nonnegative h.rankBound
    (OTSampleCaller.caller s (E k z)) (ReceiverWide.prepare (E.init k z))
    (OTSampleCaller.bind_cost s _ (price ▸ hq))
  have hfirst := SenderRuntimeHybrid.qgExec_firstFlight s keyS cfg E k z Q (cost ▸ hq) {true}
  rw [SenderWideExecution.shadow_eq_local s encS keyS cfg E k z] at hfirst
  simp only [PMF.toOuterMeasure_apply_singleton] at hfirst
  refine (abs_sub_le _ (((((FS.SenderSim.flat keyS cfg).routeCorrupt {0}).run
     (OTSampleCaller.caller s (E k z)) (ReceiverWide.prepare (E.init k z))) true).toReal) _).trans
    (add_le_add ?_ hfirst)
  rw [QGame.adv, QWorld.dist, Game.coe_advantage]
  simp only [Game.coe_succProbability]
  rw [abs_sub_comm (((((Sender.KeyGame P keyS).left k).run
    ((keyTest s encS keyS A Z) k z) ((keyTest s encS keyS A Z).init k z)) true).toReal)]
  exact hlocal


end QromOT.BatchOT.Global.AuthSender
