module

public import EchoOT.BatchOT.Model.Honest

/-!
# Objects at the write sites of the corrupt-sender proof

*Vendored excerpt* of `lean/EchoOT/BatchOT/Model/Cuts.lean` (see `VENDORED.md`): the import of
`Model.Experiments` is replaced by `Model.Honest`, and the section "Measured prefixes", built on the
old execution model, is dropped. The rest, this docstring included, is unchanged.

## The four address-oracle cells per row (flight 1)

The simulator programs, at the flight-1 boundary, the cells `F_{i,a}(z_{i,a})` and
`H_{i,a}(tᵢ, d_{i,a})` of both branches of every row (`programFirst`; `key_programFirst` checks
that the sender then opens the prescribed keys). The adversary's stage `pre` has already queried
the fresh table, so this is not an identity. The step is `OracleSet.covered_program_gap` with

* nonce `n : FirstNonce P`, uniform: per row `tᵢ`, the pads `d_{i,·}` and the pads `z_{i,·}`;
  flight 1 is `firstFlight n` and the pads are `firstPads n`;
* prefix `p := A.prefixPre Hb` (the stage `pre` only), input state `ψ := A.aux`;
* reference table `H := P.gate T` and `G n := P.gate (programFirst T (firstFlight n)
  (firstPads n) keys)`, where `keys` (the honest key on `bᵢ`, the other key on `1 - bᵢ`) and `b`
  are drawn outside; `G n` agrees with `H` outside `firstCells n` (`programFirst_same`);
* address sets `S := firstCells`, cover number `κ := firstCover P = |FirstNonce| / |Pad|`
  (`FirstCellsCover`, stated, not proved: an `F` cell lies in `|N| / |Pad|` sets, an `H` cell
  in `|N| / (|Key| |Pad|)`);
* `post n t`: the rest of the run on `G n`.

The bound `2 q_pre √κ / √|N| = 2 q_pre / √|Pad| = 2 q_pre 2⁻²⁸⁸` is the paper's `2W·2⁻²⁸⁸`.
On the other side of the comparison every query runs on `G n`; that game equals the real one
exactly, by the change of variables `(T, coins) ↦ (programFirst …, n)` at time zero.

## The seed refresh (flight 3)

`SenderAdversary.prefix2` is the measured prefix up to the receipt of flight 2: the stage `pre`,
then the stage for flight 2 with flight 1 fixed. It does not depend on the check seed.
`branch_prefix2` identifies its branches with the direct semantics. In the game where all cells
are programmed at time zero the whole prefix runs on `programFirst T …`, the frame of
`Obligations.MeasuredSliceRefreshPi`; `programFirst_piecewise_seedSlice` is the commutation that
statement requires.
-/

@[expose] public section

namespace EchoOT.BatchOT

open Finset

variable {P : Params}

/-- Program the four address-oracle cells of every row: with flight 1 `(tᵢ, dᵢ)`, pads `z i a`
and target keys `keys i a`, set `H_{i,a}(tᵢ, d_{i,a}) = z_{i,a} + d_{i,1-a}` and
`F_{i,a}(z_{i,a}) = keys_{i,a} - tᵢ`. -/
def programFirst (T : P.Table) (f1 : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (keys : P.Row → ZMod 2 → P.Key) : P.Table
  | ⟨.addrH, (i, a, t, d)⟩ =>
    if t = (f1 i).1 ∧ d = (f1 i).2 a then z i a + (f1 i).2 (a + 1) else T ⟨.addrH, (i, a, t, d)⟩
  | ⟨.addrF, (i, a, z')⟩ => if z' = z i a then keys i a - (f1 i).1 else T ⟨.addrF, (i, a, z')⟩
  | a => T a

/-- After `programFirst`, the honest sender's opening of flight 1 gives the programmed keys. -/
theorem key_programFirst (T : P.Table) (f1 : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (keys : P.Row → ZMod 2 → P.Key) (hpad : ∀ x : P.Pad, x + x = 0) (i : P.Row) (a : ZMod 2) :
    Sender.key (programFirst T f1 z keys) f1 i a = keys i a := by
  have hz : (f1 i).2 (a + 1) + (z i a + (f1 i).2 (a + 1)) = z i a := by
    rw [add_left_comm, hpad, add_zero]
  simp only [Sender.key, Params.openKey, Params.Table.addrH, Params.Table.addrF, programFirst,
    and_self, ↓reduceIte, hz, add_sub_cancel]

/-! ### Nonce, address sets and cover bound of the flight-1 write -/

variable (P) in
/-- The nonce of the flight-1 write: per row `tᵢ`, the pads `d_{i,·}`, the pads `z_{i,·}`. -/
abbrev FirstNonce := P.Row → P.Key × (ZMod 2 → P.Pad) × (ZMod 2 → P.Pad)

/-- Flight 1 determined by the nonce. -/
def firstFlight (n : FirstNonce P) : P.Flight1 := fun i => ((n i).1, (n i).2.1)

/-- The pads `z_{i,a}` determined by the nonce. -/
def firstPads (n : FirstNonce P) : P.Row → ZMod 2 → P.Pad := fun i => (n i).2.2

/-- Whether an address is one of the `4N` programmed cells. -/
def firstCell (n : FirstNonce P) : P.Addr → Bool
  | ⟨.addrH, (i, a, t, d)⟩ => decide (t = (n i).1 ∧ d = (n i).2.1 a)
  | ⟨.addrF, (i, a, z)⟩ => decide (z = (n i).2.2 a)
  | _ => false

/-- The programmed cells. -/
def firstCells (n : FirstNonce P) : Finset P.Addr := univ.filter fun a => firstCell n a = true

variable (P) in
/-- The cover number used for the flight-1 write. -/
def firstCover : ℕ := Fintype.card (FirstNonce P) / Fintype.card P.Pad

variable (P) in
/-- Every address lies in at most `firstCover P` of the sets `firstCells n`. -/
def FirstCellsCover : Prop :=
  ∀ a : P.Addr, (univ.filter fun n : FirstNonce P => a ∈ firstCells n).card ≤ firstCover P

theorem programFirst_same (T : P.Table) (n : FirstNonce P) (keys : P.Row → ZMod 2 → P.Key)
    (x : P.Addr) (hx : x ∉ firstCells n) :
    programFirst T (firstFlight n) (firstPads n) keys x = T x := by
  rcases x with ⟨d, x⟩
  cases d with
  | addrH =>
    rcases x with ⟨i, a, t, e⟩
    have h : ¬ (t = (firstFlight n i).1 ∧ e = (firstFlight n i).2 a) := by
      intro h
      apply hx
      simp only [firstCells, mem_filter, mem_univ, true_and]
      exact decide_eq_true h
    simp only [programFirst, h, ↓reduceIte]
  | addrF =>
    rcases x with ⟨i, a, z⟩
    have h : ¬ z = firstPads n i a := by
      intro h
      apply hx
      simp only [firstCells, mem_filter, mem_univ, true_and]
      exact decide_eq_true h
    simp only [programFirst, h, ↓reduceIte]
  | _ => rfl

theorem gate_programFirst_same (T : P.Table) (n : FirstNonce P) (keys : P.Row → ZMod 2 → P.Key)
    (x : P.Addr) (hx : x ∉ firstCells n) :
    P.gate (programFirst T (firstFlight n) (firstPads n) keys) x = P.gate T x := by
  simp only [Params.gate, programFirst_same T n keys x hx]

/-- The flight-1 write commutes with overwriting a seed slice. -/
theorem programFirst_piecewise_seedSlice (T v : P.Table) (ρ : P.Seed) (f1 : P.Flight1)
    (z : P.Row → ZMod 2 → P.Pad) (keys : P.Row → ZMod 2 → P.Key) :
    programFirst ((P.seedSlice ρ).piecewise v T) f1 z keys =
      (P.seedSlice ρ).piecewise v (programFirst T f1 z keys) := by
  funext x
  rcases x with ⟨d, x⟩
  cases d with
  | addrH =>
    rcases x with ⟨i, a, t, e⟩
    have hn : (⟨.addrH, (i, a, t, e)⟩ : P.Addr) ∉ P.seedSlice ρ := by
      simp only [Params.seedSlice, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => Option.some_ne_none ρ h.symm
    simp only [programFirst, Finset.piecewise_eq_of_notMem _ _ _ hn]
  | addrF =>
    rcases x with ⟨i, a, z'⟩
    have hn : (⟨.addrF, (i, a, z')⟩ : P.Addr) ∉ P.seedSlice ρ := by
      simp only [Params.seedSlice, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => Option.some_ne_none ρ h.symm
    simp only [programFirst, Finset.piecewise_eq_of_notMem _ _ _ hn]
  | _ => rfl

end EchoOT.BatchOT
