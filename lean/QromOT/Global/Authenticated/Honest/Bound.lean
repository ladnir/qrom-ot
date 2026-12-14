import QromOT.Global.Authenticated.Honest.Local
import QromOT.Global.Security.LocalPassive

/-! # Per-context bound for the native authenticated honest OT execution -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.AuthHonestLocal

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb
open QromOT.BatchOT.Passive (HonestFormat BothTails)
open AuthReceiverReplayCaller (environment compile_cost)
open AuthReceiverReplay (inputCost)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev adapter := (FS.PassiveExchange.adapter (P := P)).liftRight
  (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

/-- The passive one-challenge key test linked to the exact compiled authenticated caller. -/
def keyTest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg k := (ReceiverWide.Register P ((environment sid ∅ A Z).Reg k) ⊕ Empty) ⊕ Empty
  wires _ := inferInstance
  init k z := zeroExtend
    (zeroExtend (ReceiverWide.prepare (P := P) ((environment sid ∅ A Z).init k z)) (Wires.card Empty))
    (Wires.card Empty)
  prog k z := ((Passive.Key.R0P P encS keyS H).host _).link
    ((adapter.host _).link (OTSampleCaller.caller sid (environment sid ∅ A Z k z)))

set_option maxHeartbeats 1800000 in
/-- The native honest gap is the actual passive key test's advantage plus the
checked passive correctness and oracle errors. The compiled query budget
includes the number of authenticated foreign assignments. -/
theorem honest_bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (fmt : HonestFormat P) (tails : BothTails P H)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (k : ℕ) (z : List Bool) (Q : ℕ)
    (hq : OracleComp.IsCostBounded (portCost inputCost) (joint A ∅ Z k z) Q) :
    |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
        A ∅ Z k z) true).toReal -
     ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
        (compSim A (AuthenticatedHonest.simulator sid encS H)) ∅ Z k z) true).toReal| ≤
      ((Sender.KeyGame P keyS).adv (keyTest sid encS keyS H A Z) k z : ℝ) + Passive.εP P S H Q Q := by
  have hc : @AuthReceiverReplay.outputCost (AuthReceiverReplayCaller.LegacyCommand P) =
      @ReceiverPublicCaller.price P := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  have hb : OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price)
      (environment sid ∅ A Z k z) Q := by
    rw [← hc]
    exact compile_cost sid ∅ A Z k z hq
  have v := OTLocalPassive.four_round encS keyS H S hk he fmt tails k
    (OTSampleCaller.caller sid (environment sid ∅ A Z k z))
    (ReceiverWide.prepare ((environment sid ∅ A Z).init k z)) {true}
    (OTSampleCaller.outer_cost true sid _ hb)
  dsimp only at v
  rw [real_exec_local, ideal_exec_local, QGame.adv, QWorld.dist, Game.coe_advantage, add_comm]
  simp only [Game.coe_succProbability]
  simp only [PMF.toOuterMeasure_apply_singleton] at v
  conv at v =>
    rhs
    arg 2
    rw [QMachine.run_comp, QMachine.run_comp, QMachine.run_comp, QMachine.run_comp]
  exact v

end QromOT.BatchOT.Global.AuthHonestLocal
