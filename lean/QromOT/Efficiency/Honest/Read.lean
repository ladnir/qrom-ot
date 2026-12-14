import QromOT.Efficiency.Execution.ReadWord

/-! # Uniform word semantics of an authenticated elementary basis read -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.HonestQPTRead

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq BasisGates SessionRouting CertifiedSimLower
open Cslib.Probability

variable {W ι : Type} {L I : ι → Type}
  (w : WordInterface I) {card : ι → ℕ} (lend : ∀ j, L j ≃ Fin (card j))
  (p : WirePos W) (limit : ℕ)

/-- Lower a stamped coherent evaluation between the two basis loads. The
set-up reply is Unit, so its byte representation does not select a branch. -/
theorem lowered_stamped_read {a b : ℕ} (j : ι)
    (e : Fin (a+b) ↪ W) (loan : L j ↪ W) (x : Word a) :
    (List.ofFn <$> qLowerWith w lend p limit (ProbOracleComp.simulate (replace load)
      (ReceiverBasisRead.readWord (b := b) e x
        (fun op => ProbOracleComp.query (spec := QPorts W L I) (.inl op))
        ((fun _ => ()) <$> ProbOracleComp.query (spec := QPorts W L I) (.inr ⟨j,loan⟩))))) =
    readPort (w.channel j)
      (encProd encBits (encList encUnary) (w.request j, lentPositions p (lend j) loan))
      (List.ofFn fun i => p (e i)) a (List.ofFn (Fin.append x (0 : Word b))) := by
  rw [lower_read, readPort, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  simp only [replace, qLowerWith_map]
  rw [qLowerWith_query_inr]
  simp only [Functor.map_map]

end QromOT.BatchOT.Global.HonestQPTRead
