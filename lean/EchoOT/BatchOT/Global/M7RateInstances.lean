import EchoOT.BatchOT.Global.M6Family
import EchoOT.BatchOT.Global.M7RateCarrier
import EchoOT.Compressed.AsymHiding39
import EchoOT.Compressed.AsymCorrect38
import EchoOT.Compressed.AsymFS
import EchoOT.Compressed.AsymRank
import EchoOT.Compressed.AsymLoss

/-! # Native laws and rank margin for the growing Regev family -/

noncomputable section
namespace EchoOT.BatchOT.Global.M7Rate

open Cslib Cslib.Crypto EchoOT.BatchOTq
open FS.Growing38 FS.Asym
open EchoOT.BatchOT.General.Realization
open EchoOT.BatchOT.General.AsymRank

set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

abbrev nativeSound (k : ℕ) : (F k).Sound := sound Regev.scheme k (Regev.exactCorrect k)
abbrev nativeHide (k : ℕ) : Receiver.Rows.RowHiding (F k) :=
  FS.Growing38.rowHiding Regev.scheme k (statistical Regev.scheme k)

def bad (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ k

private theorem growthLoss_eq (k : ℕ) :
    (fun q => OTSecurity.growthLoss q (bad k)) = AsymFS.loss k := by
  funext q
  simp only [OTSecurity.growthLoss, bad, AsymFS.loss, div_eq_mul_inv, one_mul]

theorem card_rows (k : ℕ) : Fintype.card (F k).Row = rows k := Fintype.card_fin _

theorem card_label (k : ℕ) : Fintype.card (F k).L = 2 ^ (k + 6 + rows k) := by
  rw [show Fintype.card (F k).L = 2 ^ label k from bits_card _]
  congr 1
  unfold label tail
  omega

private theorem ranked (k : ℕ) (nonce : FirstNonce (F k))
    (keys : (F k).Row × ZMod 2 → (F k).KeyCoins) :
    RankedBound (F k) (fun q => OTSecurity.growthLoss q (bad k))
      (fun _ _ _ => Function.curry keys) (bad k) (FS.SenderSim.programmed nonce keys) := by
  rw [growthLoss_eq]
  apply addRank (p := bad k) _ (by unfold bad; positivity) (rankBoundAt (nativeSound k) (sec := k) le_rfl)
  refine AsymFS.firstCheckOfSound (nativeSound k) k (Sizing.shape k (n k)) ?_ rfl ?_ ?_ ?_ nonce keys
  · exact bits_card _
  · simpa only [Sizing.shape, card_rows, rows] using
      AsymFS.shapeRoomOfBits (P := F k) (2 * k) (Sizing.label k (n k))
        (bits_card (2 * k)).le (by rw [card_label]; exact le_rfl)
  · rw [card_rows, card_label]
  · rw [card_rows]
    change 6 * (k + 5 + 2 * rows k) ≤ checks k - 2 * (1 - 1)
    simp only [Nat.sub_self, mul_zero, Nat.sub_zero]
    exact le_rfl

def instances : M6Profile.Instances F where
  enc k := ProbComp.uniform (Bits (ecSize k))
  key k := ProbComp.uniform (Bits (kcSize k))
  cfg := config
  hide := nativeHide
  bad := bad
  valid k :=
    ⟨nativeSound k, ProbComp.eval_uniform (Bits (kcSize k)), ProbComp.eval_uniform (Bits (ecSize k)), (fun _ _ _ _ _ _ => rfl),
      both Regev.scheme k (statistical Regev.scheme k), (fun i => List.mem_finRange i),
      config_correct k, by unfold bad; positivity, ranked k⟩
  out := outNonempty

private theorem card_odd (k : ℕ) :
    2 ^ k ≤ Fintype.card {x : Bits (label k) // proj k x = 1} := by
  classical
  let f : LinearMap.ker (proj k) → {x : Bits (label k) // proj k x = 1} :=
    fun x => ⟨x.val + (fun _ => 1), by
      rw [map_add, LinearMap.mem_ker.mp x.property, zero_add]
      rfl⟩
  have h := Fintype.card_le_of_injective f
    (fun x y h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)))
  exact (Nat.pow_le_pow_right (by decide) (show k ≤ tail k by unfold tail; omega)).trans
    ((bits_card (tail k)).symm.le.trans ((Fintype.card_congr (tweakEquiv k)).le.trans h))

theorem loss : AsymptoticLoss F (fun k => (instances.valid k).sound) instances.hide where
  rows := by
    simp only [card_rows, rows, n]
    fun_prop
  salt k := (Nat.pow_le_pow_right (by decide) (show k ≤ 2 * k by omega)).trans
    ((bits_card (2 * k)).symm.le)
  outSalt k := (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans ((bits_card (n k)).symm.le)
  odd := card_odd
  pad k := (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans ((bits_card (n k)).symm.le)
  hidingError := Regev.rowHiding
  decoding := by
    change Negligible (fun _ => (0 : ℝ).toNNReal)
    simp

end EchoOT.BatchOT.Global.M7Rate
