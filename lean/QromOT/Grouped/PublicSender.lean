import QromOT.Grouped.PublicBody
/-! # Averaging the comparison on the actual sender tape -/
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

open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (redraw_body redraw_final SeedLaw)
variable [Nonempty (Odd P)] [Nonempty P.Offset] [Nonempty P.Salt]
    [Nonempty P.OutSalt] [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable [Disclosure S.codec] (H : RowHiding P) (hs : SeedLaw S)
include hs in
theorem redraw (f : S.Sender → ℝ) :
    mean enc f = mean enc fun s => 𝔼 l, Transcript.joint H enc fun D w =>
      𝔼 r, 𝔼 a, 𝔼 z, f (withSeeds {(resample H s D w) with
        base := r, difference := a, finalSalt := l} z) := by
  rw [redraw_body enc f H hs,redraw_final enc]
  refine congrArg _ (funext fun s => ?_)
  rw [expect_comm]
  refine expect_congr rfl fun l _ => ?_
  rw [move_joint]
  refine congrArg _ (funext fun D => funext fun w => ?_)
  exact expect_comm ..

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (k : S.First) (u : Correction P) [Nonempty S.Table]

def score (fake : Bool) := mean enc fun s => 𝔼 T, sent sid E Y ρ B k s u (data P fake) T

include hs in
theorem on_coins (fake : Bool) :
    score enc sid E Y ρ B k u fake = mean enc fun s => 𝔼 l, region sid E Y ρ B H k
      {s with finalSalt := l} u (data P fake) enc true := by
  unfold score
  rw [redraw enc H hs]
  simp only [region_true]
  rfl

variable [Nonempty (PadSwap.Shift P.L)] (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H) {d : ℕ} (M : OutputSpec P d)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

include law both M hq hs in
theorem score_loss :
    |score enc sid E Y ρ B k u false - score enc sid E Y ρ B k u true| ≤ publicCost H S Q := by
  rw [on_coins enc H hs,on_coins enc H hs]
  exact average_gap_le _ fun s => avg_le fun l =>
    region_loss sid E Y ρ B H k {s with finalSalt := l} u enc law both M hq

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
