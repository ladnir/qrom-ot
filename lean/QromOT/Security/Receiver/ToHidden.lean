module

public import QromOT.Security.Receiver.Glue
public import QromOT.Security.Receiver.Bind.Chain
public import QromOT.Security.Receiver.Rows.Score
public import QromOT.Security.Receiver.Hidden.Chain

/-!
# The corrupt-receiver chain from the real execution to the hidden world

With the receiver corrupted, the real execution of `batchOT` is the adversary, lifted past the party
port, in front of `W₀` (`exec_eq_W₀`). `QMachine.run_comp` turns both it and the adversary in front
of the hidden world `Whid` into runs of one program on the world interface, the linked program
`Y = (((A κ {1}).liftRight …).host WZ).link Z` from `zeroExtend ρ`. The chain on that program:

* `W₀` → `Wtw`: steps 1, 2a, 2, 3 (`Bind.bind_chain`), `4 Qb / √|Salt|`;
* `Wtw` → `Wrows univ`: steps 4, 4′ (`Rows.rows_gap`), `|Row| · 2 · √(paperL Qm) (τ + √(Qm/|Pad|))`;
* `Wrows univ` = `Wend (rowsPart P encS)`: the glue (`Glue.wrows_eq_wend`), exact;
* `Wend` → `Whid`: steps 5, 6, 7 (`Hidden.wend_whid`), `4 Qm / √|OutSalt| + 2 Qm / √|OddL|`.

Every step's count hypothesis is about the same program `Y`, the linked one, which is the program
whose counts `ReceiverCase` bounds.

## Main results

* `real_to_hidden`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Glue

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open QromOT.BatchOTq.Receiver.Hidden (Whid)
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **From the real execution to the hidden world**: with the receiver corrupted, the real
execution of `batchOT` and the adversary in front of the hidden world of `rowsPart` differ by at
most `4 Qb/√|Salt| + |Row|·2·√(paperL Qm)·(τ + √(Qm/|Pad|)) + 4 Qm/√|OutSalt| + 2 Qm/√|OddL|` on
every event, where `Qm` and `Qb` bound the coherent main-table and packet-hash queries of the
environment's program linked against the adversary lifted past the party port, as in
`ReceiverCase`. -/
theorem real_to_hidden (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hF : PaperFreshnessQ P) (hS : encS.eval = P.encLaw) (H : RowHiding P)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) {Qm Qb : ℕ}
    (hQm : OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm)
    (hQb : OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb) :
    |(((qExecMachine (batchOT P encS keyS) A κ {1}).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (Whid P (rowsPart P encS))).run Z ρ).toOuterMeasure S).toReal| ≤
      4 * Qb / √(Fintype.card P.Salt) +
        (Fintype.card P.Row : ℝ) * 2 * √(Freshness.paperL Qm) *
          (H.τ + √((Qm : ℝ) / Fintype.card P.Pad)) +
        4 * Qm / √(Fintype.card P.OutSalt) + 2 * Qm / √(Fintype.card (OddL P)) := by
  rw [exec_eq_W₀ P encS keyS κ A Z ρ, QMachine.run_comp, QMachine.run_comp]
  set Y := (((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
    WZ).link Z
  set ρ' := zeroExtend ρ (Wires.card (A.Reg κ))
  have h1 := Bind.bind_chain P encS Y hQb ρ' S
  have h2 := Rows.rows_gap encS hF hS H Y hQm ρ' S
  have h3 := Hidden.wend_whid (rowsPart_admissible encS) Y hQm ρ' S
  rw [wrows_eq_wend encS Y ρ'] at h2
  exact ((abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h1 h2)) h3)).trans_eq (add_assoc _ _ _).symm

end QromOT.BatchOTq.Receiver.Glue
