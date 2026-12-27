import QromOT.Grouped.EightDecodeBatch
import QromOT.Grouped.EightReceiverBound
import QromOT.Security.Passive.Dec.Step1

/-! # One sampler charge per decoded group -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding
open Cslib Cslib.Probability.PMF Finset Protocol QromOT.BatchOTq
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000

variable {S : Suite} {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK)


open Transcript.MaskGame.Stop QromOT.BatchOTq.Passive.Dec
set_option exponentiation.threshold 35000

def givenCoins (q : PMF S.SK) (c : Coins) : PMF (Input S) :=
  q.bind fun t => (𝒰 Digit).bind fun a => (𝒰 Ring.Matrix).bind fun A =>
    (𝒰 (R × R)).bind fun o => (𝒰 FieldVector).map fun d => (t,a,c,A,o,d)

theorem law_eq (p : PMF Coins) (q : PMF S.SK) :
    law (S := S) p q = p.bind (givenCoins (S := S) q) := by
  unfold givenCoins law
  rw [PMF.bind_comm (p := p)]
  exact congrArg _ (funext fun t => PMF.bind_comm _ _ _)

theorem fair [Fintype S.SK] (e : ZMod (Fintype.card Coins) ≃ Coins) :
    Honest.decoderError E sid (senderCoins e) key ≤
      Fintype.card S.G * (perGroup S coins key.eval + (2:ℝ)⁻¹ ^ 289) := by
  refine (batch E sid (senderCoins e) key).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let bad := {w | fails S w}
  let F := fun c => average (givenCoins (S := S) key.eval c) (fun w => if w ∈ bad then 1 else 0)
  have hF (c : Coins) : F c ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · refine le_trans (average_const (givenCoins (S := S) key.eval c) 0).symm.le
        (average_mono _ (fun w => ?_))
      split <;> norm_num
    · refine le_trans (average_mono _ (g := fun _ => 1) (fun w => ?_)) (average_const _ _).le
      split <;> norm_num
  have h := (le_abs_self _).trans (FreshPad.change_law (Ring.bounded e) coins F hF)
  have h' : _ ≤ (2:ℝ)⁻¹ ^ 289 := h.trans (by rw [coins_uniform]; exact per_draw e 32911 289 coin_bits)
  unfold perGroup
  rw [law_eq,law_eq,toReal_toOuterMeasure_eq_average,toReal_toOuterMeasure_eq_average,
    average_bind,average_bind,add_comm]
  simp only [senderCoins,ProbComp.eval_map,ProbComp.eval_uniform]
  exact sub_le_iff_le_add.mp h'

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding
