import QromOT.Efficiency.Sender.Advice

/-! # Fixing challenge-independent reduction coins

The approximating word program may use a fresh classical tape, independent
of the vector key. Fixing one tape works for both distributions. A uniform
pointwise implementation error is paid once on each distribution.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq

abbrev Reader (P : Params) := QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec P)

theorem fix_tape {X R : Type} [Finite R] (p q : PMF X) (tape : PMF R) (f : X → Game)
    (g : R → X → Game) (ε : NNReal)
    (approx : ∀ x, Game.advantage (f x) (tape.bind fun r => g r x) ≤ ε) :
    ∃ r, Game.advantage (p.bind f) (q.bind f) ≤
      Game.advantage (p.bind (g r)) (q.bind (g r)) + ε + ε := by
  classical
  let := Fintype.ofFinite R
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
    (fun r => Game.advantage (p.bind (g r)) (q.bind (g r)))
    (by obtain ⟨r,_⟩ := tape.support_nonempty; exact ⟨r,Finset.mem_univ _⟩)
  have h (d : PMF X) : Game.advantage (d.bind f) (tape.bind fun s => d.bind (g s)) ≤ ε := by
    rw [PMF.bind_comm tape d g]
    exact Game.advantage_bind_le_nnreal d _ _ approx
  have hmid := Game.advantage_bind_le_nnreal tape (fun s => p.bind (g s)) (fun s => q.bind (g s))
    (fun s => hr s (Finset.mem_univ _))
  refine ⟨r,?_⟩
  have hq := h q
  rw [Game.advantage_comm] at hq
  exact (Game.advantage_triangle _ _ _).trans
    ((add_le_add ((Game.advantage_triangle _ _ _).trans (add_le_add (h p) hmid)) hq).trans_eq
      (by rw [add_comm ε]))

theorem fix_vector_tape {P : Params} [Nonempty P.RowPub] [Nonempty P.Key] {R : Type} [Finite R]
    (keyS : ProbComp P.KeyCoins) (tape : PMF R) (D : Reader P) (E : R → Reader P)
    (k : ℕ) (z : List Bool) (u : R → List Bool) (ε : NNReal)
    (approx : ∀ x, Game.advantage (readOnlyTest D k z x)
      (tape.bind fun r => readOnlyTest (E r) k (u r) x) ≤ ε) :
    ∃ r, (Sender.KeyGame P keyS).adv D k z ≤
      (Sender.KeyGame P keyS).adv (E r) k (u r) + ε + ε := by
  simp only [QGame.adv, QWorld.dist, Sender.KeyGame, key_readOnly]
  exact fix_tape _ _ tape _ (fun r => readOnlyTest (E r) k (u r)) ε approx

variable {F : ℕ → Params} {n m w : ℕ → ℕ} {port : KeyReplyPort F}
  [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]

/-- The sampled tape can be fixed before applying the row hybrid. Only the
word length and the single uniform algorithm for all tape families matter.
The quantum state cannot depend on the LWE sample. -/
theorem negligible_of_tapes (format : MatrixReplyFormat F n m w port)
    (keyS : ∀ k, ProbComp (F k).KeyCoins) (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (hLaw : ∀ k, (realRow (keyS k)).map (format.codec k) = LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise)
    (D : ∀ k, Reader (F k)) (z : ℕ → List Bool)
    {R : ℕ → Type} [∀ k, Finite (R k)] (tape : ∀ k, PMF (R k))
    (u : ∀ k, R k → List Bool) (E : ∀ k, R k → Reader (F k)) {ε : ℕ → NNReal} (hε : Negligible ε)
    (approx : ∀ k x, Game.advantage (readOnlyTest (D k) k (z k) x)
      ((tape k).bind fun r => readOnlyTest (E k r) k (u k r) x) ≤ ε k)
    (lend : ℕ → Sender.KeyQ → Empty ≃ Fin 0)
    (he : ∀ r : ∀ k, R k, ∃ a, (DepQEnvironmentOn.diagonal (fun k => E k (r k))).IsQPTWithAdvice
      (cardS := fun _ _ => 0) port lend a)
    (hu : ∀ r : ∀ k, R k, PolynomiallyBounded (fun k => (u k (r k)).length)) :
    Negligible fun k => (Sender.KeyGame (F k) (keyS k)).adv (D k) k (z k) := by
  choose r hr using fun k => fix_vector_tape (keyS k) (tape k) (D k) (E k)
    k (z k) (u k) (ε k) (approx k)
  obtain ⟨a,ha⟩ := he r
  have h := key_negligible_of_lwe format keyS noise hLaw hard ha (hu r)
  exact negligible_of_le ((h.add hε).add hε) hr

end QromOT.BatchOT.Global.CertifiedSender
