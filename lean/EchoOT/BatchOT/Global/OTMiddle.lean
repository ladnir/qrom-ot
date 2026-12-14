import EchoOT.BatchOT.Global.OTKeyTests

/-! # Bounding the global real executions by the local simulator hybrids -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy CorruptSender
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- All non-query hypotheses used by the two local reductions. Every field
is a property of the primitive, the sampler, or the linear check. -/
structure Assumptions (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (p : ℝ) where
  sound : P.Sound
  keyLaw : keyS.eval = P.keyLaw
  encLaw : encS.eval = P.encLaw
  format : EchoOT.BatchOT.Passive.HonestFormat P
  tails : EchoOT.BatchOT.Passive.BothTails P H
  rows : ∀ i, i ∈ cfg.rows
  solve : cfg.solve.Correct
  nonnegative : 0 ≤ p
  rankBound : ∀ n k, General.Realization.RankedBound P (fun q => growthLoss q p) (fun _ _ _ => Function.curry k) p (FS.SenderSim.programmed n k)

abbrev senderLocal (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :=
  ((FS.SenderSim.flat keyS cfg).routeCorrupt {0}).run (caller sid A Z .sender κ z) (advice A Z .sender κ z)

abbrev honestLocal (sid : Sid) (encS : ProbComp P.EncCoins) (H : Receiver.Rows.RowHiding P)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :=
  ((passiveAdapter (P := P)).comp (Passive.SimP.WidP P encS H κ)).run
    (caller sid A Z .honest κ z) (advice A Z .honest κ z)

theorem sender_middle (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) (Q : ℕ)
    (hq : Queries A Z .sender κ z Q) :
    |((real sid encS keyS A .sender Z κ z) true).toReal -
     ((senderLocal sid keyS cfg A Z κ z) true).toReal| ≤
       ((Sender.KeyGame P keyS).adv (senderTest sid encS keyS A Z) κ z : ℝ) + OTSecurity.senderLoss Q p := by
  rw [real_local sid encS keyS A Z .sender (by decide), QGame.adv, QWorld.dist,Game.coe_advantage]
  simp only [Game.coe_succProbability]
  rw [abs_sub_comm (((((Sender.KeyGame P keyS).left κ).run _ _) true).toReal)]
  exact OTLocalSender.flat h.sound.pad_two encS keyS κ cfg h.rows h.solve h.nonnegative h.rankBound
    (caller sid A Z .sender κ z) (advice A Z .sender κ z) (OTSampleCaller.bind_cost sid _ hq)

theorem honest_middle (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) (Q : ℕ)
    (hq : Queries A Z .honest κ z Q) :
    |((real sid encS keyS A .honest Z κ z) true).toReal -
      ((honestLocal sid encS H A Z κ z) true).toReal| ≤
       ((Sender.KeyGame P keyS).adv (honestTest sid encS keyS H A Z) κ z : ℝ) + Passive.εP P h.sound H Q Q := by
  have v := OTLocalPassive.four_round encS keyS H h.sound h.keyLaw h.encLaw h.format h.tails κ
    (caller sid A Z .honest κ z) (advice A Z .honest κ z) {true} (OTSampleCaller.outer_cost true sid _ hq)
  dsimp only at v
  rw [real_local sid encS keyS A Z .honest (by decide),QGame.adv, QWorld.dist,Game.coe_advantage,add_comm]
  simp only [Game.coe_succProbability]
  simp only [PMF.toOuterMeasure_apply_singleton] at v
  conv at v =>
    rhs
    arg 2
    rw [QMachine.run_comp,QMachine.run_comp,QMachine.run_comp,QMachine.run_comp]
  exact v

end EchoOT.BatchOT.Global.OTSecurity
