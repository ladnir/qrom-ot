import EchoOT.BatchOT.Global.ReceiverLocalChain

/-! # Receiver security after sampling independent auxiliary session tables -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverLocalChain

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum EchoOT.BatchOTq EchoOT.BatchOTq.Receiver
open FS FS.ReceiverExchange

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W : Type} [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α B : Type}

/-- Sample the auxiliary bank before generating the target tables. The quantum
caller and its initial state may depend on the whole auxiliary bank. The
target tables are still private to the two worlds. No session-count factor
enters the advantage. -/
theorem mixed (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c) (κ : ℕ)
    (μ : PMF B) (Y : B → ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α)
    (ρ : B → DeviceState (Wires.card W) Ref Unit) (E : Set α) {qm qb : ℕ}
    (hm : ∀ b, OracleComp.IsCostBounded (portCost (outerPrice true)) (Y b) qm)
    (hb : ∀ b, OracleComp.IsCostBounded (portCost (outerPrice false)) (Y b) qb) :
    |((μ.bind fun b => (real encS keyS κ).run (Y b) (ρ b)).toOuterMeasure E).toReal -
      ((μ.bind fun b =>
        (((adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (Sim.Wid P (Glue.rowsPart P encS) κ)).run (Y b) (ρ b)).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c qm qb := by
  have bound b (F : Set α) := fs_distance encS keyS hS H hc κ (Y b) (ρ b) F (hm b) (hb b)
  obtain ⟨b₀, _⟩ := μ.support_nonempty
  have hn := (abs_nonneg _).trans (bound b₀ E)
  apply CloseTo.abs_toReal_sub_le hn
  apply CloseTo.bind_right
  intro b _ F
  apply (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hn]
  exact sub_le_iff_le_add'.mp ((abs_le.mp (bound b F)).2)

end EchoOT.BatchOT.Global.ReceiverLocalChain
