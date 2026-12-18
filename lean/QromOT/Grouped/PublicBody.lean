import QromOT.Grouped.PublicTail
/-! # Both-honest gap at a fixed key and correction -/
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

open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (joint_comm)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (H : RowHiding P) (k : S.First) (s : S.Sender) (u : Correction P)
    (f : P.Pairs → P.Pairs) (v : Tails H S) (T : S.Table)
variable [Disclosure S.codec] [Nonempty (Odd P)] [Nonempty S.Table] [Nonempty P.Offset]
    (enc : ProbComp P.EncCoins)

def region (keep : Bool) :=
  𝔼 r, 𝔼 d, 𝔼 z, 𝔼 T, atTail sid E Y ρ B H k
    (withSeeds {s with base := r,difference := d} z) u f T enc (fun _ _ => keep)

def sent (T : S.Table) :=
  evaluate sid E Y ρ B k s u f T (body T s k s.difference.val)

omit [Nonempty P.Offset] in
theorem region_true :
    region sid E Y ρ B H k s u f enc true =
      Transcript.joint H enc (fun D w => 𝔼 r, 𝔼 a, 𝔼 z, 𝔼 T, sent sid E Y ρ B k
        (withSeeds {(resample H s D w) with base := r,difference := a} z) u f T) := by
  simp only [region,atTail,joint_comm]
  rfl

omit [Nonempty P.Offset] in
theorem region_false :
    region sid E Y ρ B H k s u f enc false =
      Transcript.joint H enc (fun D w => bare sid E Y ρ B H k (resample H s D w) u f (aux H w)) := by
  simp only [region,atTail,bare,joint_comm]
  rfl

theorem region_step (law : enc.eval = P.encLaw) :
    |region sid E Y ρ B H k s u f enc true - region sid E Y ρ B H k s u f enc false| ≤
      rate H S :=
  avg_le fun r => avg_le fun a => avg_le fun z => tail_gap sid E Y ρ B H k
    (withSeeds {s with base := r,difference := a} z) u f enc law

def publicCost (S : Shape P) (Q : ℕ) := rate H S + (middleCost P Q + rate H S)

variable [Nonempty (PadSwap.Shift P.L)] (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H) {d : ℕ} (M : OutputSpec P d)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

include law both M hq in
theorem region_loss :
    |region sid E Y ρ B H k s u (data P false) enc true -
      region sid E Y ρ B H k s u (data P true) enc true| ≤ publicCost H S Q := by
  refine (abs_sub_le _ _ _).trans (add_le_add
    (region_step sid E Y ρ B H k s u _ enc law) ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ((abs_sub_comm ..).le.trans
    (region_step sid E Y ρ B H k s u _ enc law)))
  rw [region_false,region_false]
  exact avg_le fun D => average_gap_le _ fun w => middle sid E Y ρ B H k
    (resample H s D w) u (aux H w) both M hq

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
