/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# Counting OT queries from the two execution budgets

The adversary and environment have call budgets `pA` and `pZ`. We charge only selected
ports of their linked execution. The same polynomial bounds each choice of ports, including
the main oracle and the packet hash.
-/

public section

namespace QromOT

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

section Port

variable {ιE : Type} {LE : ιE → Type} {E : ιE → Type}

/-- Every selected port costs at most one call. -/
theorem isCostBounded_portCost_of_isQueryBounded {WZ α : Type} {cost : ιE → ℕ}
    (hcost : ∀ q, cost q ≤ 1) {Y : ProbOracleComp (QPorts WZ LE E) α} {n : ℕ}
    (hY : OracleComp.IsQueryBounded Y n) :
    OracleComp.IsCostBounded (portCost cost) Y n :=
  hY.of_le (by rintro (_ | _ | ⟨q, _⟩) <;> first | exact Nat.zero_le _ | exact hcost q)

end Port

/-- The port budget of an environment with call budget `pZ` linked against an adversary with call
budget `pA`, lifted past the party port: `(pA + 1) + pZ * (pA + 2)`. -/
noncomputable def countPoly (pA pZ : Polynomial ℕ) : Polynomial ℕ :=
  (pA + 1) + pZ * (pA + 2)

/-- `countPoly` evaluated: `(pA κ + 1) + pZ κ * (pA κ + 2)`. -/
theorem countPoly_eval (pA pZ : Polynomial ℕ) (κ : ℕ) :
    (countPoly pA pZ).eval κ = pA.eval κ + 1 + pZ.eval κ * (pA.eval κ + 2) := by
  simp only [countPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat]

section Exec

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- **Port budgets of the execution from the polynomial budgets**: for an adversary with call
budget `pA` and an environment with call budget `pZ`, the environment's program linked against the
adversary lifted past the party port, as in `qExecMachine`, makes port calls of cost at most
`(countPoly pA pZ).eval κ`, for every port cost of at most `1` on the routed interface. -/
theorem isCostBounded_portCost_exec {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv}
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) {cost : (Fin n × In) ⊕ RoutedNetQ n In NetQ → ℕ}
    (hcost : ∀ q, cost q ≤ 1) (κ : ℕ) (C : Finset (Fin n)) (z : List Bool) :
    OracleComp.IsCostBounded (portCost cost)
      ((((A κ C).liftRight (LP κ) (partySpec n In Out)).host (Z.Reg κ)).link (Z κ z))
      ((countPoly pA pZ).eval κ) := by
  rw [countPoly_eval]
  exact isCostBounded_portCost_of_isQueryBounded hcost
    (QMachine.isQueryBounded_host_link
      (QMachine.isBounded_liftRight (LP κ) (partySpec n In Out) (hA κ C)) (hZ κ z))

end Exec

end QromOT
