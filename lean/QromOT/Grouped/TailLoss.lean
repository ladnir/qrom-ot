import QromOT.Grouped.Tails

/-! # The two ciphertext comparisons can use the same prefix law -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (H : RowHiding P) (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (enc : ProbComp P.EncCoins) (split hide : Bool)

def tailScore := 𝔼 D, average (sample S H enc) fun w =>
  setupScore sid E Y ρ g T s h (headsAt H T s h split hide D w)

theorem split_terms :
    tailScore sid E Y ρ g H T s h enc split hide =
    ∑ j, term sid E Y ρ g H T s h enc split hide j := by
  simp only [tailScore,setupScore,score_sum sid E Y ρ g keyOf,average_sum,expect_sum_comm]
  rfl

theorem no_key :
    term sid E Y ρ g H T s h enc split false none =
    term sid E Y ρ g H T s h enc split true none := by
  unfold term
  refine expect_congr rfl fun D _ => congrArg _ (funext fun w => ?_)
  exact switch_eq sid E Y ρ g (by simp)

theorem fixed_tail [Nonempty P.Offset] (law : enc.eval = P.encLaw) (r : Strategy S) :
    |tailScore sid E Y ρ g H T s h enc split false -
      tailScore sid E Y ρ g H T s h enc split true| ≤ budget sid E Y ρ g H r T := by
  rw [split_terms,split_terms,Fintype.sum_option,Fintype.sum_option,no_key,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
    one_term sid E Y ρ g H T s h enc split law k r)

theorem tail_loss [∀ z, Nonempty (S.Value z)] [Nonempty S.First] [Nonempty P.Offset]
    (law : enc.eval = P.encLaw) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    {c : ℝ} (hc : 0 < c) :
    |(𝔼 T, tailScore sid E Y ρ g H T s h enc split false) -
      (𝔼 T, tailScore sid E Y ρ g H T s h enc split true)| ≤ S.tailLoss H Q c := by
  let r := actual (S := S) Classical.ofNonempty s
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans ((expect_le_expect fun T _ =>
    fixed_tail sid E Y ρ g H T s h enc split law r).trans (budget_le sid E Y ρ g H r hq hc))

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
