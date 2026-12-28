/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import CslibFrontier.Crypto.Computational.QuantumSampleBridge
import CslibFrontier.Crypto.Computational.LWE.QuantumWord

/-! # Decision LWE with one quantum advice state

The challenge is one augmented matrix in the ordinary row-major binary encoding.
The real sample contains a uniform public matrix, a fresh uniform secret and independent
errors. No oracle or state-preparation circuit is supplied. The comparison distribution
is uniform on the same matrices. This original interface leaves the dimensions and
noise law explicit and asserts no hardness for any particular parameter choices.
-/

noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- Decision LWE at modulus `2 ^ w k` for uniform strict-QPT word programs with polynomial
classical and quantum advice. Both are fixed independently of the single challenge.
It extends `NonuniformQPTDecisionLWE` by permitting one arbitrary initial quantum state. -/
def QuantumAdviceDecisionLWE (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : Prop :=
  QuantumAdviceIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

variable {n m w : ℕ → ℕ} {noise : ∀ k, PMF (ZMod (2 ^ w k))}

/-- The zero-state word assumption follows by taking an empty advice register. -/
theorem QuantumAdviceDecisionLWE.nonuniform (h : QuantumAdviceDecisionLWE n m w noise) :
    NonuniformQPTDecisionLWE n m w noise :=
  QuantumAdviceIndistinguishable.nonuniform h

/-- Repeated reads of an efficiently computed view of one matrix preserve the decision
bound. The tester receives the same advice in both games. -/
theorem QuantumAdviceDecisionLWE.readOnly (h : QuantumAdviceDecisionLWE n m w noise)
    {ι : Type} {Y : ℕ → Type} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {a : QuantumAdvice} {z : ℕ → List Bool}
    {view : ∀ k, Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) → Y k}
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView (fun _ => Matrix.toBinary) port view) :
    Negligible fun k =>
      Game.advantage
        ((LWE.publicMatrixLaw (n k) (m k) (noise k)).bind fun x =>
          readOnlyTest (D k) k (z k) (view k x))
        ((PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))).bind
          fun x => readOnlyTest (D k) k (z k) (view k x)) :=
  QuantumAdviceIndistinguishable.readOnly (enc := fun _ => Matrix.toBinary)
    (p := fun k => LWE.publicMatrixLaw (n k) (m k) (noise k))
    (q := fun k => PMF.uniformOfFintype
      (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)))) h hD hz hv

end Cslib.Crypto
