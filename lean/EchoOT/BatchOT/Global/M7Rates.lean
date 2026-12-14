import EchoOT.BatchOT.Global.M7RateFirst
import EchoOT.BatchOT.Global.M7RateInstances
import EchoOT.BatchOT.Global.M6Tests

/-! # A common negligible allowance for the three corruption cases -/

noncomputable section
namespace EchoOT.BatchOT.Global.M7Rate

open Cslib Cslib.Crypto EchoOT.BatchOTq
open EchoOT.BatchOT.General.Realization
open FS.Growing38
open scoped NNReal

set_option maxHeartbeats 1200000

private def honestError (b k : ℕ) : ℝ :=
  Passive.εP (F k) (instances.valid k).sound (instances.hide k) b b

private def senderError (b k : ℕ) : ℝ :=
  OTSecurity.senderLoss b (instances.bad k) + OTSecurity.firstLoss (F k) b

private def clip := AsymptoticLoss.cutoff instances.hide

private def receiverError (b k : ℕ) : ℝ :=
  Receiver.Case.clippedReceiverBound (instances.hide k) (clip k) b b

private theorem sender_negligible {b : ℕ → ℕ} (hb : PolynomiallyBounded b) :
    Negligible (fun k => (senderError (b k) k).toNNReal) := by
  have hstruct := AsymptoticLoss.fs_negligible hb
  have hrank := AsymptoticLoss.rank_negligible
  have hfirst : Negligible (fun k => (OTSecurity.firstLoss (F k) (b k)).toNNReal) := firstLoss_negligible hb loss.pad fun k => by
    let : Nonempty (F k).Pad := ⟨(0 : Bits (FS.Growing38.n k))⟩
    exact Fintype.card_pos
  apply negligible_of_le ((hstruct.add_fun hrank).add_fun hfirst)
  intro k
  have he : senderError (b k) k =
      (AsymFS.loss k (b k) + bad k) + OTSecurity.firstLoss (F k) (b k) := by
    change OTSecurity.senderLoss (b k) (bad k) + _ = _
    simp only [OTSecurity.senderLoss, OTSecurity.growthLoss,
      AsymFS.loss, bad, div_eq_mul_inv, one_mul]
  rw [he]
  exact (Real.toNNReal_add_le (r := AsymFS.loss k (b k) + bad k)).trans
    (add_le_add_left (Real.toNNReal_add_le (r := AsymFS.loss k (b k)) (p := bad k)) _)

private def slack (b : ℕ → ℕ) (k : ℕ) : ℝ≥0 :=
  max (honestError (b k) k).toNNReal
    (max (senderError (b k) k).toNNReal (receiverError (b k) k).toNNReal)

def rates : M6Profile.Rates instances where
  clip := clip
  pos := AsymptoticLoss.cutoff_pos instances.hide
  slack := slack
  small b hb :=
    (loss.passive_negligible (qb := b) hb).max
      ((sender_negligible hb).max (loss.receiver_negligible hb hb))
  honest b k := le_trans (Real.le_coe_toNNReal (honestError (b k) k)) (NNReal.coe_le_coe.mpr (le_max_left _ _))
  sender b k := le_trans (Real.le_coe_toNNReal (senderError (b k) k))
    (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  receiver b k := le_trans (Real.le_coe_toNNReal (receiverError (b k) k))
    (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_right _ _)))

end EchoOT.BatchOT.Global.M7Rate
