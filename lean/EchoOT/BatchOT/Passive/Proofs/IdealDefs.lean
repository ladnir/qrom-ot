module

public import EchoOT.BatchOT.Passive.Steps
public import EchoOT.BatchOT.Sender.Proofs.FirstFlight

/-!
# A5: prescribing both keys uniformly (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Proofs/Ideal.lean`: the import of
`Receiver.Proofs.Exact` is dropped and the opens of its old-model helpers with it; lines 43–49
(`expect_prod_nest`, whose proof `CorruptSender.Proofs.FirstFlight.expect_prod_nest f` is replaced
by that lemma's own proof, `rw [← univ_product_univ, expect_product]`, since the old lemma is not
vendored), lines 127–138 (`nonceOf`, `nonceEquiv`) and lines 160–234 (`padsOf`, `keysOf`,
`padsOf_program`, `keysOf_program`, `progVals_read`, `progEquiv`, `programFirst_eq`,
`uniformProgram`). These are model-free. The finite averages built on the old execution model,
`nonce_split`, `reorder_nonce` and the evaluation of the old simulator are not copied.
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive.Proofs

open Finset
open scoped BigOperators
open CorruptSender.Proofs.FirstFlight (CellVals writeCells readCells progVals
  writeCells_writeCells writeCells_readCells readCells_writeCells addrH_writeCells
  addrF_writeCells)

variable {P : Params}

namespace Ideal

/-! ### Finite averages -/

section Averages

theorem expect_prod_nest {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p : X × Y, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

end Averages

/-! ### The nonce of flight 1 -/

/-- The flight-1 nonce with flight `f1` and pads `z`. -/
def nonceOf (f1 : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) : FirstNonce P :=
  fun i => ((f1 i).1, (f1 i).2, z i)

/-- A nonce is a flight 1 and its pads. -/
def nonceEquiv : FirstNonce P ≃ P.Flight1 × (P.Row → ZMod 2 → P.Pad) where
  toFun n := (firstFlight n, firstPads n)
  invFun p := nonceOf p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### A5: prescribing both keys uniformly -/

/-- The pads read back from the `H` cells of a table: `z_{i,a} = H_{i,a}(tᵢ, d_{i,a}) - d_{i,1-a}`. -/
def padsOf (f1 : P.Flight1) (T : P.Table) : P.Row → ZMod 2 → P.Pad :=
  fun i a => T.addrH i a (f1 i).1 ((f1 i).2 a) - (f1 i).2 (a + 1)

/-- The keys read back from the `F` cells of a table: `K_{i,a} = F_{i,a}(z_{i,a}) + tᵢ`. -/
def keysOf (f1 : P.Flight1) (T : P.Table) (z : P.Row → ZMod 2 → P.Pad) :
    P.Row → ZMod 2 → P.Key :=
  fun i a => T.addrF i a (z i a) + (f1 i).1

theorem padsOf_program (f1 : P.Flight1) (T : P.Table) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    padsOf f1 (writeCells T (nonceOf f1 z) (progVals (nonceOf f1 z) K)) = z := by
  funext i a
  exact (congrArg (· - (f1 i).2 (a + 1))
    (addrH_writeCells T (nonceOf f1 z) (progVals (nonceOf f1 z) K) i a)).trans
    (add_sub_cancel_right _ _)

theorem keysOf_program (f1 : P.Flight1) (T : P.Table) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    keysOf f1 (writeCells T (nonceOf f1 z) (progVals (nonceOf f1 z) K)) z = K := by
  funext i a
  exact (congrArg (· + (f1 i).1)
    (addrF_writeCells T (nonceOf f1 z) (progVals (nonceOf f1 z) K) i a)).trans
    (sub_add_cancel _ _)

theorem progVals_read (f1 : P.Flight1) (T : P.Table) :
    progVals (nonceOf f1 (padsOf f1 T)) (keysOf f1 T (padsOf f1 T)) =
      readCells T (nonceOf f1 (padsOf f1 T)) := by
  funext i
  ext a
  · exact sub_add_cancel _ _
  · exact add_sub_cancel_right _ _

/-- The change of variables of A5. -/
def progEquiv (f1 : P.Flight1) :
    P.Table × (P.Row → ZMod 2 → P.Pad) × (P.Row → ZMod 2 → P.Key) ≃ P.Table × CellVals P where
  toFun x := (writeCells x.1 (nonceOf f1 x.2.1) (progVals (nonceOf f1 x.2.1) x.2.2),
    readCells x.1 (nonceOf f1 x.2.1))
  invFun y := (writeCells y.1 (nonceOf f1 (padsOf f1 y.1)) y.2, padsOf f1 y.1,
    keysOf f1 y.1 (padsOf f1 y.1))
  left_inv := by
    rintro ⟨T, z, K⟩
    dsimp only
    rw [padsOf_program, keysOf_program, writeCells_writeCells, writeCells_readCells]
  right_inv := by
    rintro ⟨T, R⟩
    dsimp only
    rw [writeCells_writeCells, progVals_read, writeCells_readCells, readCells_writeCells]

theorem programFirst_eq (f1 : P.Flight1) (T : P.Table) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    programFirst T f1 z K = writeCells T (nonceOf f1 z) (progVals (nonceOf f1 z) K) := by
  funext x
  rcases x with ⟨d, x⟩
  cases d with
  | addrH => rcases x with ⟨i, a, t, e⟩; rfl
  | addrF => rcases x with ⟨i, a, z'⟩; rfl
  | _ => rfl

/-- **(A5)** Prescribing both keys of every row uniformly leaves a uniform table. -/
theorem _root_.EchoOT.BatchOT.Passive.Proofs.uniformProgram : UniformProgram P := by
  intro f1 g
  calc (𝔼 T : P.Table, 𝔼 z : P.Row → ZMod 2 → P.Pad, 𝔼 K : P.Row → ZMod 2 → P.Key,
        g (programFirst T f1 z K))
      = 𝔼 x : P.Table × (P.Row → ZMod 2 → P.Pad) × (P.Row → ZMod 2 → P.Key),
          g (programFirst x.1 f1 x.2.1 x.2.2) := by
        simp only [expect_prod_nest]
    _ = 𝔼 y : P.Table × CellVals P, g y.1 :=
        Fintype.expect_equiv (progEquiv f1) _ _ fun x => by
          rw [programFirst_eq]
          simp only [progEquiv, Equiv.coe_fn_mk]
    _ = 𝔼 T : P.Table, g T := by
        simp only [expect_prod_nest, Fintype.expect_const]

end Ideal

end EchoOT.BatchOT.Passive.Proofs
