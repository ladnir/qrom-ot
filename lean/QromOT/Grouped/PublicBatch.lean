import QromOT.Grouped.PublicKey
/-! # Honest comparison on the two actual receiver and sender tapes -/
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

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable [Nonempty (Odd P)] [Nonempty P.Offset] [Nonempty P.Salt]
    [Nonempty P.OutSalt] [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable [Nonempty S.Table] [Nonempty S.D] [Nonempty P.OutSeed] (key : ProbComp P.KeyCoins)
variable (fake : Bool)

def uniformScore := mean enc fun s => average (S.receiverCoins key).eval fun r =>
  (Switch.uniform (observeBook sid E Y ρ B s r.choice r.matrix fake) true).toReal

omit [Nonempty S.Table] [Nonempty S.D] [Nonempty (Odd P)] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty S.codec.Random] in
theorem receiver_average (f : (S.G → S.A) → P.OutSeed → ℝ) :
    average (S.receiverCoins key).eval (fun r => f r.choice r.matrix) =
      𝔼 v, 𝔼 b, f b v := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  simp only [receiverCoins,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    average_bind,Transcript.point_average,average_const,average_uniform]
  exact expect_comm ..

variable {d : ℕ} (M : OutputSpec P d)
include M in
theorem uniform_eq :
    uniformScore sid E Y ρ B enc key fake =
      𝔼 v, 𝔼 b : S.G → S.A, 𝔼 k, score enc sid E Y ρ B k (v,linear v b) fake := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  unfold uniformScore score mean
  simp only [across]
  refine congrArg _ (funext fun s => ?_)
  rw [receiver_average key (fun b v => (Switch.uniform
    (observeBook sid E Y ρ B s b v fake) true).toReal)]
  simp only [uniform_book]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun T _ => choice_law sid E Y ρ B s v fake M T k

variable [Disclosure S.codec] [Nonempty (PadSwap.Shift P.L)] (H : RowHiding P)
    (hs : Transcript.SeedLaw S) (law : enc.eval = P.encLaw) (both : Passive.BothTails P H)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

include law both hs M hq in
theorem uniform_loss :
    |uniformScore sid E Y ρ B enc key false - uniformScore sid E Y ρ B enc key true| ≤
      publicCost H S Q := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  rw [uniform_eq sid E Y ρ B enc key false M,uniform_eq sid E Y ρ B enc key true M]
  exact avg_le fun v => avg_le fun b => avg_le fun k =>
    score_loss enc H hs sid E Y ρ B k (v,linear v b) law both M hq

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
