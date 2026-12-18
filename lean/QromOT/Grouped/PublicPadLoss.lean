import QromOT.Grouped.PublicPads

/-! # The public transcript after removing all packet masks -/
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

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (H : RowHiding P) (k : S.First) (s : S.Sender) (u : Correction P)
    (f : P.Pairs → P.Pairs) (v : Tails H S) (T : S.Table)
variable [Disclosure S.codec] (both : Passive.BothTails P H)

def padCost (P : Params) (Q : ℕ) : ℝ := Q * 2 / √(Fintype.card (PadSwap.Shift P.L))
variable [Nonempty (PadSwap.Shift P.L)] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)

include both hq in
theorem fixed_pads :
    |(𝔼 z, 𝔼 J, stripped sid E Y ρ B H k (withSeeds s z) u f v (setPads T J)) -
     (𝔼 J, 𝔼 p, evaluate sid E Y ρ B k s u f (setPads T J) (blank H k s v p T))| ≤
        padCost P Q := by
  rw [on_real sid E Y ρ B H k s u f v T both,← on_fake sid E Y ρ B H k s u f v T both]
  let run := onPads sid E Y ρ B H k s u f v T
  have he (n : PadSwap.Shift P.L) :
      (𝔼 x : S.Draw, run x.2.1 (realView (fun _ => false) x.1 x.2.1)) =
      𝔼 x : S.Draw, run (swap n x).2.1 (fakeView (fun _ => false) x) :=
    (Fintype.expect_equiv ((PadSwap.exchange n).trans (PadSwap.translate (fun _ => false) n))
      _ _ fun x => congrArg (run (swap n x).2.1) (PadSwap.view_eq _ n x).symm).symm
  have e := congrArg (fun t : PadSwap.Shift P.L → ℝ => 𝔼 n, t n) (funext he)
  rw [expect_const univ_nonempty,expect_comm] at e
  dsimp only [run] at e
  rw [e]
  exact avg_le fun x => cost sid E Y ρ B hq (setPads T x.2.1)
    (fun n => setPads T (swap n x).2.1) _ (pad_disjoint x.1) (set_off T x) _

include both hq in
theorem pad_loss [Nonempty S.Table] :
    |(𝔼 z, 𝔼 T, stripped sid E Y ρ B H k (withSeeds s z) u f v T) -
     (𝔼 p, 𝔼 T, evaluate sid E Y ρ B k s u f T (blank H k s v p T))| ≤ padCost P Q := by
  have e : (𝔼 z, 𝔼 T, stripped sid E Y ρ B H k (withSeeds s z) u f v T) =
      𝔼 T, 𝔼 z, 𝔼 J, stripped sid E Y ρ B H k (withSeeds s z) u f v (setPads T J) := by
    conv_rhs => rw [expect_comm]
    exact expect_congr rfl fun _ _ => fresh_pads _
  have e' : (𝔼 p, 𝔼 T, evaluate sid E Y ρ B k s u f T (blank H k s v p T)) =
      𝔼 T, 𝔼 J, 𝔼 p, evaluate sid E Y ρ B k s u f (setPads T J) (blank H k s v p T) := by
    rw [expect_comm]
    exact fresh_pads _
  rw [e,e']
  exact avg_le fun T => fixed_pads sid E Y ρ B H k s u f v T both hq

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
