import QromOT.Efficiency.Execution.WordCost
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Typed port charges for uniform quantum callers with advice -/

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

variable {ι : ℕ → Type} {L E : (k : ℕ) → ι k → Type}
    {Z : DepQEnvironmentOn L E} {w : DepWordInterface E}
    {card : ∀ k, ι k → ℕ} {lend : ∀ k q, L k q ≃ Fin (card k q)}

/-- Each import and each word on any path is paid for by the same clock.
The auxiliary word can be arbitrary advice. It does not need a sampler. -/
theorem port_budget_of_advice {a : QuantumAdvice}
    (h : Z.IsQPTWithAdvice w lend a) {width : ℕ → ℕ}
    (hw : PolynomiallyBounded width) (fits : ∀ k q r, (w.reply k q r).length ≤ width k)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ (k : ℕ) (cost : ι k → ℕ) (rate : ℕ),
        (∀ q, (w.request k q).length ≤ T k → cost q ≤ rate) →
        OracleComp.IsCostBounded (portCost cost) (Z k (z k)) (T k * rate) := by
  obtain ⟨pos,hprog,_⟩ := h
  obtain ⟨c,d,hclock⟩ := hprog.query_bounds
  let len := fun k => (encEnvParam ⟨k,width k,z k⟩).length
  have hlen : PolynomiallyBounded len := by
    change PolynomiallyBounded (fun k =>
      (encProd encUnary (encProd encUnary encBits) (k, width k, z k)).length)
    have unary (a : ℕ) : (encUnary a).length = a := List.length_replicate
    simp only [length_encProd, unary, encBits, Function.Embedding.refl_apply]
    exact (((PolynomiallyBounded.const 2).mul .id).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hw).add (.const 1)).add hz)
  refine ⟨fun k => c * (len k + 1) ^ d,
    (PolynomiallyBounded.const c).mul ((hlen.add (.const 1)).pow d), ?_⟩
  intro k cost rate hcost
  obtain ⟨hq,hs⟩ := hclock ⟨k,width k,z k⟩
  exact portCost_of_word_bounds (w.atParam k) (lend k) (pos k) (width k) (fits k)
    hq hs cost hcost

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
