import QromOT.Efficiency.Execution.FixTape

/-! # Uniform implementation of a vector test with independent reduction coins -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq

variable {F : ℕ → Params} {port : KeyReplyPort F}

/-- Once the tape has been fixed, the same word program takes it through
its classical input. The initial advice is fixed before the vector is drawn.
The approximation is required for every vector, including malformed keys. -/
structure Implementation (port : KeyReplyPort F) (D : ∀ k, Reader (F k)) (z : ℕ → List Bool) where
  Tape : ℕ → Type
  [finite : ∀ k, Finite (Tape k)]
  tape : ∀ k, PMF (Tape k)
  aux : ∀ k, Tape k → List Bool
  bound : ℕ → ℕ
  poly : PolynomiallyBounded bound
  fits : ∀ k t, (aux k t).length ≤ bound k
  program : ∀ k, Reader (F k)
  lend : ℕ → Sender.KeyQ → Empty ≃ Fin 0
  advice : QuantumAdvice
  efficient : (DepQEnvironmentOn.diagonal program).IsQPTWithAdvice
    (cardS := fun _ _ => 0) port lend advice
  error : ℕ → NNReal
  negligible : Negligible error
  correct : ∀ k x, Game.advantage (readOnlyTest (D k) k (z k) x)
    ((tape k).bind fun r => readOnlyTest (program k) k (aux k r) x) ≤ error k

variable {n m w : ℕ → ℕ} [∀ k, Nonempty (F k).Row]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]

theorem Implementation.key_bound (format : MatrixReplyFormat F n m w port)
    (keyS : ∀ k, ProbComp (F k).KeyCoins) (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (hLaw : ∀ k, (realRow (keyS k)).map (format.codec k) = LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) {D : ∀ k, Reader (F k)} {z : ℕ → List Bool}
    (impl : Implementation port D z) :
    Negligible fun k => (Sender.KeyGame (F k) (keyS k)).adv (D k) k (z k) := by
  let := impl.finite
  refine negligible_of_tapes format keyS noise hLaw hard D z impl.tape impl.aux
    (fun k _ => impl.program k) impl.negligible impl.correct impl.lend
    (fun _ => ⟨impl.advice,impl.efficient⟩) ?_
  intro r
  exact impl.poly.mono (Filter.Eventually.of_forall fun k => impl.fits k (r k))

end QromOT.BatchOT.Global.CertifiedSender
