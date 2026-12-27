module

public import QromOT.Security.OracleSimulation.InitialMixture
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.AdaptivePair
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.OuterCell
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation

/-! # Adaptive pair bound for the OT score

An output may select a pair whose reverse orientation is inadmissible. Its score is
then zero. We only require an injective address selector in admissible orientations.
The OT interface retains disjointness, although the current outer-cell estimate
also allows the selected cell to coincide with the first address.
-/

public section

namespace QromOT.BatchOT

open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC.Quantum OracleHistory

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type}
  [∀ x, Fintype (Val x)] [∀ x, Nonempty (Val x)]
  {V Ref β : Type} [Wires V] [Fintype Ref] [DecidableEq Ref] [Fintype β]

/-- Average the pair score over the uniform table and a closed execution starting
from a possibly mixed device state, keeping the reference register. -/
theorem closed_pair_le_of_outerCell {Q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) β}
    (hz : TableLocal Ref Q Y) (ρ : DeviceState (Wires.card V) Ref Unit)
    (t : β → X × X) (G : β → Table Val → ℝ) (adm : X → X → Prop) (o : (z w : X) → Val z → X)
    (Γ : X → X → Table Val → ℝ) (ε : ℝ) (κ : ℕ)
    (ht : ∀ b, (t b).1 ≠ (t b).2) (hG : ∀ b T, 0 ≤ G b T)
    (hGΓ : ∀ b T, G b T ≤ Γ (t b).1 (t b).2 T ∧ G b T ≤ Γ (t b).2 (t b).1 T)
    (hΓ0 : ∀ z w T, 0 ≤ Γ z w T) (hΓ1 : ∀ z w T, Γ z w T ≤ 1) (hκ : 0 < κ)
    (hadm : ∀ z w T, ¬ adm z w → Γ z w T = 0)
    (hinj : ∀ z w, adm z w → Function.Injective (o z w))
    (_hne : ∀ z w, adm z w → ∀ y, o z w y ≠ z)
    (hH2 : ∀ z w, adm z w → ∀ T : Table Val, (Fintype.card (Val (o z w (T z))) : ℝ)⁻¹ *
      ∑ v : Val (o z w (T z)), Γ z w (Function.update T (o z w (T z)) v) ≤ ε)
    (hκV : ∀ z w, adm z w → κ ≤ Fintype.card (Val z)) :
    (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) ρ).map Prod.fst b).toReal ≤
        pairLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
  classical
  refine closed_average_le_of_pure Y G ρ fun ψ hψ =>
    hz.expect_le_of_pair (Γ := Γ) ψ hψ ht hG ?_ ?_
  · intro z w b he T
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hGΓ b T).1
    · exact (hGΓ b T).2
  · intro z w _ ξ hs hu
    by_cases ha : adm z w
    · refine (sum_mul_norm_sq_slice_le_of_outerCell (hinj z w ha) (hΓ0 z w) (hΓ1 z w)
        (hH2 z w ha) hu (sum_norm_sq_occupiedAt_le hs)).trans ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
      exact add_le_add_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
        (Nat.cast_nonneg Q) (by exact_mod_cast hκ) (by exact_mod_cast hκV z w ha))) _
    · simp only [hadm z w _ ha, zero_mul, Finset.sum_const_zero]
      positivity

end QromOT.BatchOT
