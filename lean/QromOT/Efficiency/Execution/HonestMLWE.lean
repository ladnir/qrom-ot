import QromOT.Efficiency.Execution.HonestSeededChallenge

/-! # The fully seeded passive test with the batch169 module-LWE import -/

noncomputable section

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOT.Instance (batch169)

variable {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}

/-- The passive test submits the batch169 module-LWE query via the checked
pivot switch, using seeded target and foreign oracle backends. -/
abbrev mlweTest (sid : Sid) (encS : ProbComp batch169.EncCoins)
    (keyS : ProbComp batch169.KeyCoins) (H : RowHiding batch169)
    (h : Seeded.Hashes batch169) (foreign : ForeignSeed.Hashes batch169 Sid)
    (A : AuthenticatedReceiver.RealAdv batch169 sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := batch169) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) :=
  Final.switchDist (fullySeededKeyTest sid encS keyS H h foreign A Z budget)

/-- The passive key advantage is recovered from the fully seeded concrete
module-LWE test with the exact pivot-success denominator. -/
theorem passive_mlwe_adv (sid : Sid) (encS : ProbComp batch169.EncCoins)
    (keyS : ProbComp batch169.KeyCoins) (hk : keyS.eval = batch169.keyLaw)
    (H : RowHiding batch169) (h : Seeded.Hashes batch169) (foreign : ForeignSeed.Hashes batch169 Sid)
    (hout : ∀ d, Nonempty (batch169.Out d))
    (A : AuthenticatedReceiver.RealAdv batch169 sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := batch169) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) (k : ℕ) (z : List Bool) {Q Qw : ℕ}
    (hq : AuthenticatedOT.Queries sid ∅ A Z k z Q Qw) (hb : Q + Qw ≤ budget k) :
    (Sender.KeyGame batch169 keyS).adv (AuthHonestLocal.keyTest sid encS keyS H A Z) k z =
      Final.MLWEGame.adv (mlweTest sid encS keyS H h foreign A Z budget) k z / Final.pivotSucc :=
  (fully_seeded_adv sid encS keyS H h foreign hout A Z budget k z hq hb).symm.trans
    (Final.keyGame_adv_eq_div keyS hk _ k z)


/-- The switched, fully seeded passive test imports at most one module-LWE
challenge, with each reply interpreted by the checked pivot switch. -/
theorem mlweTest_one_read (sid : Sid)
    (encS : ProbComp batch169.EncCoins) (keyS : ProbComp batch169.KeyCoins)
    (H : RowHiding batch169) (h : Seeded.Hashes batch169) (foreign : ForeignSeed.Hashes batch169 Sid)
    (A : AuthenticatedReceiver.RealAdv batch169 sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := batch169) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) (k : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      (mlweTest sid encS keyS H h foreign A Z budget k z) 1 :=
  Extraction.isCostBounded_liftReply (fun _ => Final.swK) (fun _ => 1)
    (fullySeededKeyTest_one_read sid encS keyS H h foreign A Z budget k z)

end QromOT.BatchOT.Global.CertifiedHonest
