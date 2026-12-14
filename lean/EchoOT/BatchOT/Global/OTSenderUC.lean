import EchoOT.BatchOT.Global.OTMiddle
import EchoOT.BatchOT.Global.SenderWideExecution

/-! # Corrupt-sender bound on the shared global OT experiments -/
noncomputable section
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Public queries made before the first delivery can meet a hidden first-flight cell. -/
def firstLoss (P : Params) (Q : ℕ) : ℝ :=
  Q * (2 * √(firstCover P)) / √(Fintype.card (FirstNonce P))

theorem sender (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ} (h : Assumptions encS keyS cfg H p)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool)
    (Q : ℕ) (hq : Queries A Z .sender κ z Q) :
    |((real sid encS keyS A .sender Z κ z) true).toReal -
     ((ideal sid (OTSimulator.simulator sid encS keyS cfg H A) .sender Z κ z) true).toReal| ≤
       ((Sender.KeyGame P keyS).adv (senderTest sid encS keyS A Z) κ z : ℝ) + OTSecurity.senderLoss Q p + firstLoss P Q := by
  let B := OTFold.caller A {0} Z
  have mid := sender_middle sid encS keyS cfg H h A Z κ z Q hq
  have eqPrice : @ReceiverPublicCaller.price P = ReceiverActivation.cost := by
    funext x
    rcases x with q | ⟨⟩ <;> rfl
  have budget : OracleComp.IsCostBounded (portCost ReceiverActivation.cost) (B κ z) Q := by
    rw [← eqPrice]
    exact hq
  have last := SenderRuntimeHybrid.qgExec_firstFlight sid keyS cfg B κ z Q budget {true}
  rw [SenderWideExecution.shadow_eq_local sid encS keyS cfg B κ z] at last
  simp only [PMF.toOuterMeasure_apply_singleton] at last
  rw [ideal_sender]
  exact (abs_sub_le _ (((senderLocal sid keyS cfg A Z κ z) true).toReal) _).trans (add_le_add mid last)

end EchoOT.BatchOT.Global.OTSecurity
