import QromOT.Grouped.EightDiscard
import QromOT.Grouped.SaltedEight

/-! # Adaptive packet bound for all the one-head groups -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
namespace Stop


open QromOT.BatchOTq
set_option exponentiation.threshold 500

open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
set_option exponentiation.threshold 6000

def loss (Q : ℕ) (c : ℝ) :=
  7*c + 28 * (pairLoss Q * (√(rmsCap^2 / (4*c)) + √((Q : ℝ) / Fintype.card Pad)) ^ 2)

def rareCost : ℝ := 7 / (108 * (2:ℝ)^4930)

theorem penalty_bound : (𝔼 A, penalty A) ≤ rareCost := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [penalty,← sum_filter,sum_const,nsmul_eq_mul]
  rw [rareCost,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 108 * (#{A | Exceptional A} : ℝ) * 2^4930 ≤ (Fintype.card Ring.Matrix : ℝ) := by
    exact_mod_cast Ring.rare
  linarith only [h]

theorem penalty_mean (i : S.G) :
    (𝔼 T : S.Book, penalty ((table T).matrix i)) ≤ rareCost := by
  rw [resample (X := S.Value) ⟨.matrix,i⟩ (fun T => penalty ((table T).matrix i))]
  refine expect_le univ_nonempty fun T _ => ?_
  simp only [table,Function.update_self]
  exact penalty_bound

variable {W Ref β : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype β]
    (Z : S.Book → ProbOracleComp (ClosedPorts W) β)
    (ρ : Device W Ref) (p : β → S.KeysMsg)
    {Q : ℕ} (hz : TableLocal (Val := S.Value) Ref Q Z) {c : ℝ} (hc : 0 < c)

include hz hc in
theorem packet_tail (i : S.G) :
    (𝔼 T, ∑ y, (closed (Z T) ρ y).toReal * discarded T (p y) i) ≤ loss Q c := by
  have ht : ∑ x, Cells.weight Z ρ x = 1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [Cells.weight,← mul_sum,sum_toReal,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact mul_inv_cancel₀ (by positivity)
  let e := fun x : β × S.Book => digits x.2 (p x.1) i
  let r := fun x => maximum (e x)
  have hk : ∀ x a, e x a ≤ e x (r x) := fun x => max_le_at (e x)
  have hp (x : β × S.Book) : 0 ≤ Cells.weight Z ρ x :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have eq : (𝔼 T, ∑ y, (closed (Z T) ρ y).toReal * discarded T (p y) i) =
      ∑ x, Cells.weight Z ρ x * ∑ a ∈ univ.erase (r x), e x a := by
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Fintype.sum_prod_type,sum_comm
      (s := (univ : Finset β))]
    simp only [Cells.weight,discarded,mul_sum,mul_assoc]
    rfl
  rw [eq]
  have hpairs := fun a b (hab : a ≠ b) =>
    (S.cells i).pair_closed layout (Cells.clip_fresh (danger i)
      (danger_le i) (danger_side i) hc (danger_mean i)) hz ρ (fun y => p y i) hab
  refine (clip_discard (Cells.weight Z ρ) hp ht e r hk c hpairs).trans_eq ?_
  rw [card_digit]
  norm_num [loss]

include hz hc in
theorem group_mean (i : S.G) :
    (𝔼 T, average (closed (Z T) ρ) fun y => groupCharge T (p y) i) ≤
      loss Q c + rareCost := by
  refine le_trans ?_ (add_le_add (packet_tail Z ρ p hz hc i) (penalty_mean i))
  rw [← expect_add_distrib]
  refine expect_le_expect fun T _ => ?_
  refine (average_mono _ (fun y => group_charge T (p y) i)).trans_eq ?_
  simp only [average,mul_add,sum_add_distrib,← sum_mul,sum_toReal,one_mul]

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
