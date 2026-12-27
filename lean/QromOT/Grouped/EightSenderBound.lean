import QromOT.Grouped.EightSchedules
import QromOT.Grouped.EightLatticeLive

/-! # Corrupt sender in the shared authenticated oracle execution -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Lattice
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol Suite Suite.Encoding
open Suite.SenderGame
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2000000

def senderLoss (Q : ℕ) : ℝ :=
  ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^257 + (99/100) * (2:ℝ)⁻¹ ^ 40 +
    Q * 2 / √(Fintype.card Pad)

variable {S : Suite} {dec : Decoder} {Sid AQ AR : Type} [Fintype Sid] [DecidableEq Sid]
    {LA : ℕ → AQ → Type} (E : (suite S dec).Encoding Sid) (sid : Sid) (enc : ProbComp Coins)
    {k m d : ℕ} (D : CheckSpec (suite S dec) k m) (M : OutputSpec (suite S dec) d)
    (sz : ScheduleSize (suite S dec) k m)

include D M sz in
theorem sender_bound (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {0} AQ AR LA)
    (j : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {0} Z j z) Q) :
    let J := joint A {0} Z
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {0} Z j z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (Checkpoint.simulator E sid key A)
        {0} Z j z true).toReal| ≤
      ((senderTests E sid enc (J j z) (J.init j z)).map (gap (G := S.G))).sum + senderLoss Q := by
  dsimp only
  let J := joint A {0} Z
  have h := sender_mlwe E sid enc A Z j z
  dsimp only at h
  rw [Checkpoint.real_trial E sid (J j z) (J.init j z) enc key (joint_allowed E sid {0} A Z j z)] at h
  rw [Checkpoint.ideal_trial]
  have tc := Checkpoint.trial_check E sid (J j z) (J.init j z) M key
    (counts sz) (checked D sz) hq
  have tw := Checkpoint.trial_write E sid (J j z) (J.init j z) key hq
  exact (abs_sub_le _ _ _).trans (add_le_add h ((abs_sub_le _ _ _).trans
    (add_le_add (tc.trans (add_le_add_right (suffix M sz) _)) tw)))

end QromOT.BatchOT.Grouped.Eight.Lattice
