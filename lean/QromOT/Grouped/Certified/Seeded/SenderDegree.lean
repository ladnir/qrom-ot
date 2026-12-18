import QromOT.Grouped.Certified.Seeded.Sender
import QromOT.Grouped.LatticeParams

/-! # The seeded degree for the growing four-way instance

For `shape k` (`n k = k + 1` groups of four branches, `count k = 30 k + 54` checks, `n k`
payloads) both honest parties read at most `110 k + 194` table cells in one execution, so the
sender test is reproduced exactly by one polynomial per purpose of degree
`degree k Q = 2 * (Q + 110 k + 194)`, linear in the caller budget `Q` and in `k`.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Lattice FS.Growing

theorem honestReads_shape (k : ℕ) : honestReads (shape k) = 110 * k + 194 := by
  simp only [honestReads, replyReads, payloadReads, startReads, checkReads, finishReads]
  change 6 + Fintype.card (Fin (n k)) + 3 * (Fintype.card (Fin (n k)) *
      Fintype.card (Fin 2 → ZMod 2)) + 2 * Fintype.card (Fin (count k)) + 2 * n k +
    (3 * Fintype.card (Fin (n k)) + 1) + (5 + Fintype.card (Fin (n k)) +
      Fintype.card (Fin (count k))) + n k = _
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [count, rawRows, n]
  ring

/-- The degree of the seeded family for the sender test of `shape k`, caller budget `Q`. -/
def degree (k Q : ℕ) : ℕ := 2 * (Q + honestReads (shape k))

theorem degree_eq (k Q : ℕ) : degree k Q = 2 * Q + 220 * k + 388 := by
  rw [degree, honestReads_shape]
  ring

/-- **The degree is polynomial** whenever the caller budget is. -/
theorem degree_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded fun k => degree k (q k) := by
  simp only [degree_eq]
  exact (((PolynomiallyBounded.const 2).mul hq).add
    ((PolynomiallyBounded.const 220).mul PolynomiallyBounded.id)).add (.const 388)

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
