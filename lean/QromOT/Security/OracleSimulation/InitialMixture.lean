module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryHybrid
import CslibFrontier.Probability.PMF.Expect

/-! # A common initial mixture for an entire family of closed OT programs -/

public section

namespace QromOT.BatchOT

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open OracleHistory

/-- Average a uniform bound over the independent part of the initial state. -/
theorem average_initial_le {I T : Type} [Fintype I] [Fintype T] (p : PMF I)
    (c : ℝ) (F : I → T → ℝ) {B : ℝ} (h : ∀ i, c * ∑ t, F i t ≤ B) :
    c * ∑ t, ∑ i, (p i).toReal * F i t ≤ B := by
  calc
    _ = ∑ i, (p i).toReal * (c * ∑ t, F i t) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_left_comm c]
    _ ≤ ∑ i, (p i).toReal * B := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- The register may be entangled with an arbitrary reference. The decomposition is
chosen before the table, so each pure component has the original uniform table law. -/
theorem closed_average_le_of_pure {V Ref T α : Type} [Wires V] [Fintype Ref]
    [DecidableEq Ref] [Fintype T] [Fintype α]
    (Y : T → ProbOracleComp (ClosedPorts V) α) (G : α → T → ℝ)
    (s : DeviceState (Wires.card V) Ref Unit) {B : ℝ}
    (h : ∀ (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1),
      (Fintype.card T : ℝ)⁻¹ * ∑ t, ∑ b, G b t *
        ((ProbOracleComp.runWith (closedHandler V) (Y t) (pureDeviceState ψ hψ)).map
          Prod.fst b).toReal ≤ B) :
    (Fintype.card T : ℝ)⁻¹ * ∑ t, ∑ b, G b t *
      ((ProbOracleComp.runWith (closedHandler V) (Y t) s).map Prod.fst b).toReal ≤ B := by
  classical
  obtain ⟨p, φ, hφ, hp⟩ := map_fst_runWith_closedHandler_eq_bind_pure (V := V) s
  have key (t : T) : ∑ b, G b t *
      ((ProbOracleComp.runWith (closedHandler V) (Y t) s).map Prod.fst b).toReal =
      ∑ i, (p i).toReal * ∑ b, G b t * ((ProbOracleComp.runWith (closedHandler V) (Y t)
        (pureDeviceState (φ i) (hφ i))).map Prod.fst b).toReal := by
    simp only [hp, Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  simp only [key]
  exact average_initial_le p _ _ fun i => h (φ i) (hφ i)

end QromOT.BatchOT
