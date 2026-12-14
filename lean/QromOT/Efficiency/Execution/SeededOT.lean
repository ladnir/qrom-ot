import QromOT.Global.Authenticated.OT
import QromOT.Efficiency.Execution.HonestFull
import QromOT.Efficiency.Sender.SeededGlobal

/-! # Global OT reduced to two seeded tests

Only the reductions know the caller budgets. The simulator is unchanged.
An activation is charged separately since a local delivery can trigger
private oracle reads even with no public queries. The reduction uses this
extra allowance for sampling and leaves the distance terms unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthenticatedOT
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplayCaller
open AuthenticatedReceiver (RealAdv IdealAdv)
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def seededBound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (S : P.Sound) (p c : ℝ)
    (h : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid)
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
    (k : ℕ) (z : List Bool) (b N : ℕ) : ℝ :=
  if e : C = ∅ then
    ((Sender.KeyGame P keyS).adv (CertifiedHonest.fullySeededKeyTest sid encS keyS H h foreign
      A (e ▸ Z) (fun _ => b)) k z : ℝ) + Passive.εP P S H b b
  else if e : C = {0} then
    let B := CertifiedSender.activation P * (4 * (b + N))
    ((Sender.KeyGame P keyS).adv (CertifiedSender.seededTest sid keyS h foreign B b A (e ▸ Z)) k z : ℝ) +
      OTSecurity.senderLoss b p + OTSecurity.firstLoss P b
  else if C = {1} then Receiver.Case.clippedReceiverBound H c b b
  else 0

theorem simulator_seeded_bound (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : Receiver.Rows.RowHiding P) {p : ℝ} (h : OTSecurity.Assumptions encS keyS cfg H p)
    (hout : ∀ d, Nonempty (P.Out d)) :
    ∀ A : RealAdv P sid AQ AR LA,
      ∀ (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
        (k : ℕ) (z : List Bool) (Q Qw N : ℕ) (c : ℝ)
        (hsh : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid),
        0 < c → Queries sid C A Z k z Q Qw →
        OracleComp.IsCostBounded (portCost CertifiedSender.localCalls) (joint A C Z k z) N →
        |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
            A C Z k z) true).toReal -
          ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
            (simulator sid encS keyS cfg H A) C Z k z) true).toReal| ≤
          seededBound sid encS keyS H h.sound p c hsh foreign A C Z k z (Q + Qw) N := by
  intro A C Z k z Q Qw N c hsh foreign hc hq hn
  refine (simulator_bound sid encS keyS cfg H h A C Z k z Q Qw c hc hq).trans_eq ?_
  unfold seededBound bound
  by_cases he : C = ∅
  · subst C
    simp only [dite_true]
    rw [CertifiedHonest.fully_seeded_adv sid encS keyS H hsh foreign hout A Z _ k z hq le_rfl]
  simp only [dite_eq_right he]
  by_cases hs : C = {0}
  · subst C
    simp only [dite_true]
    rw [CertifiedSender.seededTest_adv sid h.sound.pad_two encS keyS hsh foreign hout A Z k z hq.replay hn]
  simp only [dite_eq_right hs]

theorem exists_simulator_seeded (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : Receiver.Rows.RowHiding P) {p : ℝ} (h : OTSecurity.Assumptions encS keyS cfg H p)
    (hout : ∀ d, Nonempty (P.Out d)) :
    ∀ A : RealAdv P sid AQ AR LA, ∃ S : IdealAdv P sid AQ AR LA,
      ∀ (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
        (k : ℕ) (z : List Bool) (Q Qw N : ℕ) (c : ℝ)
        (hsh : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid),
        0 < c → Queries sid C A Z k z Q Qw →
        OracleComp.IsCostBounded (portCost CertifiedSender.localCalls) (joint A C Z k z) N →
        |((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS)
            A C Z k z) true).toReal -
          ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
            S C Z k z) true).toReal| ≤
          seededBound sid encS keyS H h.sound p c hsh foreign A C Z k z (Q + Qw) N := by
  intro A
  exact ⟨simulator sid encS keyS cfg H A, simulator_seeded_bound sid encS keyS cfg H h hout A⟩

end QromOT.BatchOT.Global.AuthenticatedOT
