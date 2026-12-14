module

public import EchoOT.LocalUC
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Size is a separate assumption for native codecs

The native ports specify cancellation and canonicality. The same laws hold
after independent, verifiable padding, even when the padding length grows
faster than any polynomial in the security parameter.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC Cslib
open Filter

/-- Preserve the base codec and verify the entire padding on input. -/
def prefixCodec {X : Type} (base : Codec X) (padding : Word) : Codec X where
  encode x := padding ++ base.encode x
  decode w := if w.take padding.length = padding then base.decode (w.drop padding.length) else none
  decode_encode x := by
    simp [base.decode_encode]
  canonical := by
    intro w x h
    by_cases accepted : w.take padding.length = padding
    · rw [ite_eq_left accepted] at h
      calc
        padding ++ base.encode x = w.take padding.length ++ w.drop padding.length := by
          rw [accepted, base.canonical h]
        _ = w := List.take_append_drop _ _
    · simp [accepted] at h

/-- Valid native port words can have exponential encoded length although
the underlying object and its base encoding are unchanged. -/
def exponentialCodec {X : Type} (base : Codec X) (n : ℕ) : Codec X :=
  prefixCodec base (List.replicate (2 ^ n) false)

theorem exponentialCodec_length {X : Type} (base : Codec X) (n : ℕ) (x : X) :
    ((exponentialCodec base n).encode x).length = 2^n + (base.encode x).length := by
  simp [exponentialCodec, prefixCodec]

theorem exponentialCodec_notPolynomial {X : Type} (base : Codec X) (x : X) :
    ¬ PolynomiallyBounded (fun n => ((exponentialCodec base n).encode x).length) := by
  intro bounded
  have small := bounded.eventually_lt_two_pow
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp small
  have q := hN N le_rfl
  rw [exponentialCodec_length] at q
  omega

end EchoOT.HonestSimulation.Decision
