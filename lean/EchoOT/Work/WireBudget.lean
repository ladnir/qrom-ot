import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-!
# Renaming wires keeps a port budget

`isCostBounded_simulate_wireMap`: a program whose port calls cost at most `n` still does after its
wires are renamed along an embedding (`wireMap f`). It is the potential-free case of cslib's
`IsCostBoundedPot.simulate_wireMap`.

The same statement is proved in the case module `BatchOTq/Sender/Case/Lift.lean`
(`Sender.Case.isCostBounded_simulate_wireMap`); the counting files of the efficiency layer use
this copy, so that the exports use no theorem of a case module (audit M7j-X1p, P3).
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Quantum

/-- **Renaming wires keeps a port budget.** -/
theorem isCostBounded_simulate_wireMap {ι V V' β : Type} {L Q : ι → Type} (f : V ↪ V')
    {cost : ι → ℕ} {program : ProbOracleComp (QPorts V L Q) β} {n : ℕ}
    (h : OracleComp.IsCostBounded (portCost (LE := L) (WZ := V) cost) program n) :
    OracleComp.IsCostBounded (portCost (LE := L) (WZ := V') cost)
      (ProbOracleComp.simulate (wireMap f) program) n := by
  have := ((OracleComp.IsCostBoundedPot.of_isCostBounded (Φ := fun _ : β => 0) (m := 0) h
    fun _ => le_rfl).simulate_wireMap f).toIsCostBounded
  rwa [Nat.zero_add] at this

end Cslib.Crypto.Protocols.UC.Quantum
