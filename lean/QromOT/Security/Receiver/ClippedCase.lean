module

public import QromOT.Security.Receiver.Case
public import QromOT.Security.Receiver.Rows.ClippedScore

/-! # The corrupt-receiver simulation with a clipped row bound -/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Case

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open Rows (RowHiding)
open HiddenSpike (OddL)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The bound for both adaptive pads at public cutoff `c`. Only the row term changes. -/
noncomputable def clippedReceiverBound (H : RowHiding P) (c : ℝ) (qm qb : ℕ) : ℝ :=
  4 * qb / √(Fintype.card P.Salt) +
    (Fintype.card P.Row : ℝ) * 2 *
      (c + Freshness.paperL qm * (√(H.τ ^ 2 / (4*c)) + √((qm : ℝ) / Fintype.card P.Pad)) ^ 2) +
    4 * qm / √(Fintype.card P.OutSalt) + 2 * qm / √(Fintype.card (OddL P))

/-- The original straight-line receiver simulator satisfies the clipped bound. -/
theorem receiverCase_clipped (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : RowHiding P) {c : ℝ} (hc : 0 < c) :
    ReceiverCase P encS keyS (Sim.simR P (Glue.rowsPart P encS)) (clippedReceiverBound H c) := by
  apply Sim.receiverCase_of_whid
  intro _ _ _ A κ _ _ _ _ _ _ Z ρ S qm qb hm hb
  rw [exec_eq_W₀ P encS keyS κ A Z ρ, QMachine.run_comp, QMachine.run_comp]
  let Y := (((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
    _).link Z
  let ρ' := zeroExtend ρ (Wires.card (A.Reg κ))
  have hbnd := Bind.bind_chain P encS Y hb ρ' S
  have hrows := Rows.rows_gap_clipped encS hS H Y hm ρ' S hc
  have hend := Hidden.wend_whid (Glue.rowsPart_admissible encS) Y hm ρ' S
  rw [Glue.wrows_eq_wend encS Y ρ'] at hrows
  exact ((abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hbnd hrows)) hend)).trans_eq
    (add_assoc _ _ _).symm

end QromOT.BatchOTq.Receiver.Case
