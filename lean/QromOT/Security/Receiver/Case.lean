module

public import QromOT.Security.Receiver.ToHidden
public import QromOT.Security.Receiver.Ideal
public import QromOT.Security.Receiver.FreshnessProof

/-!
# The corrupt-receiver case

With the receiver corrupted, `batchOT` emulates `fbatchOT` with the simulator
`simR P (rowsPart P encS)`, up to

`4 Qb/√|Salt| + |Row|·2·√(paperL Qm)·(τ + √(Qm/|Pad|)) + 4 Qm/√|OutSalt| + 2 Qm/√|OddL|`,

where `Qm` and `Qb` bound the environment's coherent main-table and packet-hash queries, linked
against the adversary lifted past the party port.

* Real execution to the hidden world: `Glue.real_to_hidden`, with freshness discharged by
  `FreshnessProof.paperFreshnessQ`.
* Hidden world to ideal execution: step 8, exact (`Sim.receiverCase_of_whid`).

The hypotheses left are the encryption-coin law `hS` and row hiding `H` (Module-LWE).

## Main results

* `receiverBound`: the bound as a function of `Qm` and `Qb`.
* `receiverCase`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Case

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- The corrupt-receiver bound, as a function of the main-table count `Qm` and the packet-hash
count `Qb`. -/
noncomputable def receiverBound (H : RowHiding P) (Qm Qb : ℕ) : ℝ :=
  4 * Qb / √(Fintype.card P.Salt) +
    (Fintype.card P.Row : ℝ) * 2 * √(Freshness.paperL Qm) *
      (H.τ + √((Qm : ℝ) / Fintype.card P.Pad)) +
    4 * Qm / √(Fintype.card P.OutSalt) + 2 * Qm / √(Fintype.card (OddL P))

/-- **The corrupt-receiver case**: `ReceiverCase` holds for the simulator
`simR P (rowsPart P encS)` with the bound `receiverBound P H`, given the encryption-coin law and
row hiding. -/
theorem receiverCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : RowHiding P) :
    ReceiverCase P encS keyS (Sim.simR P (Glue.rowsPart P encS)) (receiverBound P H) :=
  Sim.receiverCase_of_whid P (Glue.rowsPart P encS) encS keyS (receiverBound P H)
    fun _ _ _ A κ _ _ _ _ _ _ Z ρ S _ _ hm hb =>
      Glue.real_to_hidden encS keyS (FreshnessProof.paperFreshnessQ P) hS H A κ Z ρ S hm hb

end QromOT.BatchOTq.Receiver.Case
