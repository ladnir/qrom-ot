import QromOT.Grouped.PublicRate
/-! # Ciphertext loss under the passive first-message distribution -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Hidden (Odd Noise Masks)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (CoreSame avg_le)
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (swap realView fakeView)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (padSet pad_disjoint set_off toggle)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (joint resample aux mean across move_joint)

open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (complete sample close_weighted offsets_pair)
open FS General.Realization.AsymFS

theorem true_le (p : PMF Bool) : (p true).toReal ≤ 1 := by
  have h := sum_toReal p
  rw [Fintype.sum_bool] at h
  exact le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) h.le

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (H : RowHiding P) (k : S.First) (s : S.Sender) (u : Correction P)
    (f : P.Pairs → P.Pairs) (v : Tails H S) (T : S.Table)
variable (enc : ProbComp P.EncCoins)
def atTail (keep : S.Keep) :=
  Transcript.joint (S := S) H enc fun D w => evaluate sid E Y ρ B k s u f T
    (packet H T (Transcript.resample H s D w) k keep (Transcript.aux H w) (encode T s s.difference.val))

variable [Nonempty P.Offset]
theorem tail_dist (keep : S.Keep) :
    let p := encode T s s.difference.val
    atTail sid E Y ρ B H k s u f T enc keep =
      average (offsetLaw H enc T k keep p)
        (fun c => evaluate sid E Y ρ B k s u f T (complete s p c)) := by
  dsimp only [atTail,Transcript.joint]
  rw [offsets_pair]
  simp only [offsetLaw,headLaw,average_bind,average_uniform,average_map]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  unfold sample
  congr 1

theorem one_tail (law : enc.eval = P.encLaw) :
    |atTail sid E Y ρ B H k s u f T enc (fun _ _ => true) -
      atTail sid E Y ρ B H k s u f T enc (fun _ _ => false)| ≤
       scoreCost H T k (fun _ _ => false) := by
  rw [tail_dist,tail_dist]
  have hp : 0 ≤ scoreCost H T k (fun _ _ => false) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _
  exact (close_weighted _ _ hp zero_le_one (offset_close H enc T k _ law _) _
    (fun _ => ENNReal.toReal_nonneg) (fun _ => true_le _)).trans_eq (one_mul _)

variable [Nonempty S.Table]
theorem tail_gap (law : enc.eval = P.encLaw) :
    |(𝔼 T, atTail sid E Y ρ B H k s u f T enc (fun _ _ => true)) -
      (𝔼 T, atTail sid E Y ρ B H k s u f T enc (fun _ _ => false))| ≤ rate H S := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans ((expect_le_expect (fun T _ =>
    one_tail sid E Y ρ B H k s u f T enc law)).trans (mean_charge H k))

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
