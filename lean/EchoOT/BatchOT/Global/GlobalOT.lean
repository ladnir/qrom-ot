import EchoOT.BatchOT.Global.OTSenderUC
import EchoOT.BatchOT.Global.OTHonestUC

/-! # One global real/ideal theorem for four-round batch OT

The parties share one session-addressed quantum oracle with the environment.
The simulator is chosen once from the real adversary and the public scheme.
The query parameter counts the original adversary and environment together.
The key-game advantage is evaluated on the exhibited test. Bounding its
gate complexity is a separate obligation.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable ReceiverDummy
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Evaluate a case bound with a specified advantage for the exhibited key test. -/
def boundWith (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound) (p c : ℝ)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (Q : ℕ)
    (adv : QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec → ℝ) : Case → ℝ
  | .honest => adv (honestTest sid encS keyS H A Z) + Passive.εP P S H Q Q
  | .sender => adv (senderTest sid encS keyS A Z) + OTSecurity.senderLoss Q p + firstLoss P Q
  | .receiver => Receiver.Case.clippedReceiverBound H c Q Q

abbrev bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound) (p c : ℝ)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) (Q : ℕ) :=
  boundWith sid encS keyS H S p c A Z Q (fun D => ((Sender.KeyGame P keyS).adv D κ z : ℝ))

/-- Distinguishing bound for the explicitly constructed global simulator. -/
theorem simulator_bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p) (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (j : Case) (κ : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ) (hc : 0 < c) (hq : Queries A Z j κ z Q) :
    |((real sid encS keyS A j Z κ z) true).toReal -
      ((ideal sid (OTSimulator.simulator sid encS keyS cfg H A) j Z κ z) true).toReal| ≤
      bound sid encS keyS H h.sound p c A Z κ z Q j := by
  cases j with
  | honest => exact honest sid encS keyS cfg H h A Z κ z Q hq
  | sender => exact sender sid encS keyS cfg H h A Z κ z Q hq
  | receiver => exact receiver sid encS keyS h.encLaw cfg H A Z κ z Q c hc hq

/-- Every real adversary has one simulator that works for all environments
and all three static corruption cases with at least one honest party. -/
theorem exists_simulator (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p) :
    ∀ (A : Adv P Sid AQ AR LA), ∃ S : OTReceiverTransport.IAdv P Sid AQ AR LA,
      ∀ (Z : Env P Sid AQ AR LA) (j : Case) (κ : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ),
      0 < c → Queries A Z j κ z Q →
      |((real sid encS keyS A j Z κ z) true).toReal - ((ideal sid S j Z κ z) true).toReal| ≤
        bound sid encS keyS H h.sound p c A Z κ z Q j := by
  intro A
  refine ⟨OTSimulator.simulator sid encS keyS cfg H A,?_⟩
  exact fun Z => simulator_bound sid encS keyS cfg H h A Z

/-- Use separate caller budgets in the same experiment. The simulator is
independent of both allowances. -/
theorem exists_simulator_by_caller (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p) :
    ∀ (A : Adv P Sid AQ AR LA), ∃ S : OTReceiverTransport.IAdv P Sid AQ AR LA,
      ∀ (Z : Env P Sid AQ AR LA) (j : Case) (κ : ℕ) (z : List Bool) (QA QZ : ℕ) (c : ℝ), 0 < c →
      OracleComp.IsCostBounded (ReceiverDummyCostsByCaller.count .adversary)
        (ReceiverDummyCostsByCaller.track (OTFold.pin A j.parties) Z κ z) QA →
      OracleComp.IsCostBounded (ReceiverDummyCostsByCaller.count .environment)
        (ReceiverDummyCostsByCaller.track (OTFold.pin A j.parties) Z κ z) QZ →
      |((real sid encS keyS A j Z κ z) true).toReal - ((ideal sid S j Z κ z) true).toReal| ≤
        bound sid encS keyS H h.sound p c A Z κ z (QA+QZ) j := by
  intro A
  obtain ⟨S,hs⟩ := exists_simulator sid encS keyS cfg H h A
  exact ⟨S,fun Z j κ z QA QZ c hc ha hz =>
    hs Z j κ z (QA+QZ) c hc (queries_add A Z j κ z ha hz)⟩

end EchoOT.BatchOT.Global.OTSecurity
