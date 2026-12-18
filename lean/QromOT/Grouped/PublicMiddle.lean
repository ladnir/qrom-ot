import QromOT.Grouped.PublicPadLoss
/-! # The central comparison with all ciphertext tails replaced -/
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
    {d : ℕ} (M : OutputSpec P d)
    [Nonempty (Odd P)] [Nonempty S.Table] [Nonempty (PadSwap.Shift P.L)] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)

def bare := 𝔼 r, 𝔼 a, 𝔼 z, 𝔼 T,
    stripped sid E Y ρ B H k (withSeeds {s with base := r,difference := a} z) u f v T
def clean := 𝔼 p, 𝔼 r,
    exposedMean sid E Y ρ B (blank H k s v p) k {s with base := r} u f

include both hq in
theorem bare_clean :
    |bare sid E Y ρ B H k s u f v - clean sid E Y ρ B H k s u f v| ≤ padCost P Q := by
  have eq : clean sid E Y ρ B H k s u f v =
      𝔼 r, 𝔼 a, 𝔼 p, 𝔼 T,
        evaluate sid E Y ρ B k {s with base := r,difference := a} u f T (blank H k s v p T) := by
    unfold clean exposedMean
    rw [expect_comm]
    refine expect_congr rfl fun r _ => ?_
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun p _ => ?_
    rw [expect_comm]
    conv_rhs => rw [expect_comm]
    exact expect_congr rfl fun T _ => (Fintype.expect_equiv
      (toggle T s (hash T k (blank H k s v p T))) _ _ fun _ => rfl).symm
  rw [eq]
  exact avg_le fun r => avg_le fun a => pad_loss sid E Y ρ B H k
    {s with base := r,difference := a} u f v both hq

def middleCost (P : Params) (Q : ℕ) := padCost P Q + 4 * readCost P Q + padCost P Q

include both M hq in
theorem middle :
    |bare sid E Y ρ B H k s u (data P false) v - bare sid E Y ρ B H k s u (data P true) v| ≤
      middleCost P Q := by
  unfold middleCost
  refine (abs_sub_le _ (clean sid E Y ρ B H k s u (data P true) v) _).trans (add_le_add ?_ ?_)
  · refine (abs_sub_le _ _ _).trans
      (add_le_add (bare_clean sid E Y ρ B H k s u (data P false) v both hq)
        (show |clean sid E Y ρ B H k s u (data P false) v -
          clean sid E Y ρ B H k s u (data P true) v| ≤ _ from ?_))
    exact avg_le fun p => both_halves sid E Y ρ B _ k s u M hq (stable_blank H k s v p)
  · rw [abs_sub_comm]
    exact bare_clean sid E Y ρ B H k s u (data P true) v both hq

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
