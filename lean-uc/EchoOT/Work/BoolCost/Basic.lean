import Cslib.Computability.Circuit.Boolean.Basic
import Cslib.Computability.Circuit.Composition

/-! # Boolean cost of a map on bit strings

`BoolCost f c`: some circuit over cslib's De Morgan basis (`Cslib.Circuits.Boolean.signature`:
fan-in-two AND and OR, NOT, and the two constants, every gate counted) with `a` inputs and `b`
outputs and at most `c` gates computes `f` on every input. Inputs and the choice of output wires
are free (cslib's `Circuit.size` counts gates only), so projections, duplications and
permutations of bits cost nothing.

The basis with constants is used rather than the constant-free one
(`CslibFrontier.Computability.Circuit.Boolean.DeMorgan`): without constants no function on zero
input bits has a circuit, and a family indexed by empty memory must be able to return a constant.
A constant costs one gate here and two (`x ∧ ¬x`) in the constant-free basis when an input
exists, so the two measures differ by at most a factor of two.

These two declarations are the interface with the work predicate (plan-qpt, 1.2) and are fixed.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Circuits

/-- Bit strings of length `m`, the classical memory of the work model. -/
abbrev Bits (m : ℕ) := Fin m → Bool

/-- `BoolCost f c`: some cslib De Morgan circuit (constants allowed) with `a` inputs, `b` outputs
and at most `c` gates computes `f`. Inputs and output wiring are free. -/
def BoolCost {a b : ℕ} (f : Bits a → Bits b) (c : ℕ) : Prop :=
  ∃ C : Circuit Boolean.signature a b, C.size ≤ c ∧ C.Computes Boolean.interpretation f

end Cslib.Crypto.Protocols.UC.Quantum
