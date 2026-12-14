import QromOT.Efficiency.Execution.TapeReader

/-! # Single-matrix QPT loss before applying any computational assumption -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq

variable {F : ℕ → Params} {port : KeyReplyPort F}

open Turing.MultiTapeTM
variable {n m w : ℕ → ℕ} [∀ k, Nonempty (F k).Row]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]

/-- A single uniform closed test suffices at all parameters. The chosen tape,
row and surrounding rows occupy polynomial classical advice independent of the
challenge. Compilation keeps the original quantum advice. The implementation
error is charged once on each side of the vector experiment. -/
theorem Implementation.oneMatrix (format : MatrixReplyFormat F n m w port)
    (keyS : ∀ k, ProbComp (F k).KeyCoins) (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (hLaw : ∀ k, (realRow (keyS k)).map (format.codec k) = LWE.publicMatrixLaw (n k) (m k) (noise k))
    {D : ∀ k, Reader (F k)} {z : ℕ → List Bool}
    (impl : Implementation port D z) :
    ∃ (T : ℕ → List Bool → Game) (aux : ℕ → List Bool),
      IsQPTWithAdvice impl.advice encBool T ∧ PolynomiallyBounded (fun k => (aux k).length) ∧
      ∀ k, (Sender.KeyGame (F k) (keyS k)).adv (D k) k (z k) ≤
        Fintype.card (F k).Row * Game.advantage
          ((LWE.realEnsemble n m w noise k).bind fun x => T k (encProd encBits encBits (aux k,x)))
          ((LWE.uniformEnsemble n m w k).bind fun x => T k (encProd encBits encBits (aux k,x))) +
        impl.error k + impl.error k := by
  let := impl.finite
  choose r hr using fun k => fix_vector_tape (keyS k) (impl.tape k) (D k) (fun _ => impl.program k)
    k (z k) (impl.aux k) (impl.error k) (impl.correct k)
  let u k := impl.aux k (r k)
  have hu : PolynomiallyBounded (fun k => (u k).length) :=
    impl.poly.mono (Filter.Eventually.of_forall fun k => impl.fits k (r k))
  choose c hc using fun k => exists_matrix_context (n k) (m k) (noise k) (keyS k)
    (format.codec k) (hLaw k) (impl.program k) k (u k)
  obtain ⟨T, aux, hT, haux, heq⟩ :=
    (format.efficient_insert c).exists_advised_closed_test impl.efficient hu
  refine ⟨T, aux, hT, haux, fun k => ?_⟩
  apply (hr k).trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  simpa only [LWE.realEnsemble, LWE.uniformEnsemble, PMF.bind_map, Function.comp_def, heq]
    using hc k

end QromOT.BatchOT.Global.CertifiedSender
