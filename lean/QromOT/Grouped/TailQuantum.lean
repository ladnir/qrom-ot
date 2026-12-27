module

public import QromOT.Grouped.CipherLaw
public import QromOT.Grouped.Translate

/-! # Total tail loss after a quantum prefix choosing the first message -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open QromOT.BatchOTq.Receiver.Rows
open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open Finset

variable {P : Params} (S : Shape P) (H : RowHiding P)

/-- Fix the tie breaking as a function of just the vector of scores.
In particular it cannot depend on the seed-pad oracle. -/
def best (f : S.A → ℝ) : S.A :=
  let : Nonempty S.A := ⟨S.bits.symm 0⟩
  Classical.choose (exists_max_image univ f univ_nonempty)

theorem best_le (f : S.A → ℝ) (a : S.A) : f a ≤ f (S.best f) := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  exact (Classical.choose_spec (exists_max_image univ f univ_nonempty)).2 a (mem_univ _)

def retain (T : S.Table) (k : S.First) (i : S.G) : S.A :=
  S.best (S.rms H i T (keys T k i))

theorem best_cost (f : S.A → ℝ) (a : S.A) (ha : ∀ t, f t ≤ f a) :
    (∑ t, if decide (t = S.best f) then 0 else f t) = ∑ t ∈ univ.erase a, f t := by
  have e := le_antisymm (S.best_le f a) (ha (S.best f))
  have h : ∑ t, (if decide (t = S.best f) then 0 else f t) =
      ∑ t ∈ univ.erase (S.best f), f t := by
    rw [← sum_erase_add _ _ (mem_univ (S.best f))]
    simp only [decide_true, ↓reduceIte, add_zero]
    exact sum_congr rfl fun t ht => by simp [(mem_erase.mp ht).1]
  rw [h, sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _), e]

def tailLoss (Q : ℕ) (c : ℝ) : ℝ :=
  Fintype.card S.G * ((↑(Fintype.card S.A - 1) : ℝ) * c +
    (Fintype.card S.A : ℝ) * (↑(Fintype.card S.A - 1) : ℝ) / 2 *
      (pairLoss Q * (√(H.τ^2 / (4*c)) + √((Q : ℝ) / Fintype.card P.Pad)) ^ 2))

variable [∀ x, Nonempty (S.Value x)]
  {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}
  {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ S.Table × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} [Wires WZ] [Wires O] {β : Type}
  [Fintype β] [Fintype M.State] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

theorem expected_tail_cost {c : ℝ} (hc : 0 < c)
    (hM : HandlerTableLocal M Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (p : β → S.First) :
    (∑ x, (M.runState Z ρ x).toReal * scoreCost H (e x.2).1 (p x.1)
      (only (S.retain H (e x.2).1 (p x.1)))) ≤ S.tailLoss H Q c := by
  simp only [scoreCost, only, retain, mul_sum]
  rw [sum_comm]
  unfold tailLoss
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  obtain ⟨keep,hk,hb⟩ := S.head_bound H i hc hM hZ ρ p
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  exact congrArg ((M.runState Z ρ x).toReal * ·) (S.best_cost _ _ (hk _ _))

end QromOT.BatchOT.Grouped.Shape
