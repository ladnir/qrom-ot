import QromOT.Security.Receiver.ClippedCase
import QromOT.Security.FiatShamir.Receiver.Counts

/-! # Receiver hybrids for a caller with independent auxiliary oracle tables -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverLocalChain

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum QromOT.BatchOTq QromOT.BatchOTq.Receiver

variable {P : Params} [Nonempty P.Table]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W : Type} [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- The same interactive caller observes the full receiver chain, with separate
bounds on main and packet queries. It may use auxiliary tables fixed independently
of the two tables sampled by the worlds and start entangled with a reference. -/
theorem flat_distance (encS : ProbComp P.EncCoins) (hS : encS.eval = P.encLaw)
    (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) {qm qb : ℕ}
    (hm : OracleComp.IsCostBounded (portCost (mainCost P)) Y qm)
    (hb : OracleComp.IsCostBounded (portCost (bindCost P)) Y qb) :
    |(((W₀ P encS).run Y ρ).toOuterMeasure E).toReal -
      (((Sim.Wid P (Glue.rowsPart P encS) κ).run Y ρ).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c qm qb := by
  rw [Sim.wid_eq_whid]
  have hbnd := Bind.bind_chain P encS Y hb ρ E
  have hrows := Rows.rows_gap_clipped encS hS H Y hm ρ E hc
  have hend := Hidden.wend_whid (Glue.rowsPart_admissible encS) Y hm ρ E
  rw [Glue.wrows_eq_wend encS Y ρ] at hrows
  exact ((abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hbnd hrows)) hend)).trans_eq
    (add_assoc _ _ _).symm

open FS FS.ReceiverExchange

variable [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- Run the complete receiver chain on a four-port quantum caller, including its
adaptive first and challenge queries. These two independent tables are sampled by
the FS adapter. The security loss charges the main and binding ports separately. -/
theorem fs_distance (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) {qm qb : ℕ}
    (hm : OracleComp.IsCostBounded (portCost (outerPrice true)) Y qm)
    (hb : OracleComp.IsCostBounded (portCost (outerPrice false)) Y qb) :
    |(((real encS keyS κ).run Y ρ).toOuterMeasure E).toReal -
      (((((adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (Sim.Wid P (Glue.rowsPart P encS) κ)).run Y ρ).toOuterMeasure E).toReal| ≤
        Case.clippedReceiverBound H c qm qb := by
  have pm : lowerPrice (P := P) true = mainCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  have pb : lowerPrice (P := P) false = QromOT.BatchOTq.bindCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  rw [← wrappedRun encS keyS κ, wrapped, QMachine.run_comp, QMachine.run_comp]
  exact flat_distance encS hS H hc κ _ _ E (pm ▸ linkPrice true Y hm) (pb ▸ linkPrice false Y hb)

end QromOT.BatchOT.Global.ReceiverLocalChain
