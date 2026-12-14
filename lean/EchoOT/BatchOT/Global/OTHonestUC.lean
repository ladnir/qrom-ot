import EchoOT.BatchOT.Global.OTMiddle
import EchoOT.BatchOT.Global.PassiveWideExecution

/-! # Honest-party bound on the shared global OT experiments -/
noncomputable section
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem honest (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p) (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (κ : ℕ) (z : List Bool) (Q : ℕ) (hq : Queries A Z .honest κ z Q) :
    |((real sid encS keyS A .honest Z κ z) true).toReal -
     ((ideal sid (OTSimulator.simulator sid encS keyS cfg H A) .honest Z κ z) true).toReal| ≤
       ((Sender.KeyGame P keyS).adv (honestTest sid encS keyS H A Z) κ z : ℝ) + Passive.εP P h.sound H Q Q := by
  rw [ideal_honest]
  unfold ideal Case.parties
  rw [PassiveWideExecution.ideal_eq_local]
  exact honest_middle sid encS keyS cfg H h A Z κ z Q hq

end EchoOT.BatchOT.Global.OTSecurity
