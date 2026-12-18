import QromOT.Grouped.Certified.Reduction.TableAux.Words
import QromOT.Grouped.FirstBank
import QromOT.Grouped.KeyTest
import QromOT.Grouped.Globals

/-! # X4o (overlays): first-match overlays of typed entries on a table

`overlay L T x = (L.dlookup x).getD (T x)`: the first entry of `L` at `x` wins, else `T x`.
This is the read semantics of both overlays of the classical table view:

* **programmed cache.** `local_program`: programming the batch `w` at the honest position
  overlays `w` on the local table (`ProgrammableRO.State.lookup_program`); with
  `overlay_append` a cache kept newest batch first is one overlay. `local_fresh` (Globals)
  is the empty cache.
* **patch.** `overlay_slice`: the entries of a slice (`Slice.write`) listed over any list of
  indices containing every index. `overlay_patch`: the patch of `Switch.initial`,
  `program k z (S.matrices.write T M) K` (`n k` matrix cells, then `FirstBank.put` of the
  inner and outer banks), is the overlay of `patchEntries` (outer cells, inner cells, matrix
  cells). The entry lists are the boot data; their order is free up to coverage.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

variable {P : Params} {S : Shape P}

/-- **First-match overlay** of typed entries on a table. -/
def overlay (L : List (Σ x : S.Address, S.Value x)) (T : S.Table) : S.Table :=
  fun x => (L.dlookup x).getD (T x)

theorem overlay_nil (T : S.Table) : overlay [] T = T := rfl

theorem overlay_append (L₁ L₂ : List (Σ x : S.Address, S.Value x)) (T : S.Table) :
    overlay (L₁ ++ L₂) T = overlay L₁ (overlay L₂ T) := by
  funext x
  induction L₁ with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨y, v⟩ := e
    by_cases h : x = y
    · subst h
      simp [overlay, List.dlookup_cons_eq]
    · simp only [overlay, List.cons_append] at ih ⊢
      rw [List.dlookup_cons_ne _ ⟨y, v⟩ h, List.dlookup_cons_ne _ ⟨y, v⟩ h]
      exact ih

/-! ### The programmed cache -/

variable {Sid : Type} [DecidableEq Sid]

/-- **Programming at the honest position overlays the batch on the local table.** -/
theorem local_program (sid : Sid) (g : State Sid S.Value) (w : List (Σ x : S.Address, S.Value x)) :
    localTable sid (g.program (.component (⟨sid, none⟩ : Position Sid 2)) w).2 =
      overlay w (localTable sid g) := by
  funext x
  simp only [localTable, overlay]
  rw [State.lookup_program]
  simp

/-! ### Slices and the patch of the first packet -/

section Slices
variable {I Y : Type}

/-- The entries of a slice written with `v`, listed over `l`. -/
def sliceEntries (A : Slice S.Value I Y) (l : List I) (v : I → Y) :
    List (Σ x : S.Address, S.Value x) :=
  l.map fun j => ⟨A.cell j, (A.code j).symm (v j)⟩

theorem dlookup_slice (A : Slice S.Value I Y) (v : I → Y) :
    ∀ (l : List I) (j : I), j ∈ l →
      (sliceEntries A l v).dlookup (A.cell j) = some ((A.code j).symm (v j))
  | [], _, h => absurd h List.not_mem_nil
  | i :: l, j, h => by
    by_cases hij : j = i
    · subst hij
      exact List.dlookup_cons_eq _ _ _
    · have hne : A.cell j ≠ A.cell i := fun e => hij (A.cell.injective e)
      rw [sliceEntries, List.map_cons, List.dlookup_cons_ne _ _ hne]
      exact dlookup_slice A v l j ((List.mem_cons.mp h).resolve_left hij)

theorem dlookup_slice_none (A : Slice S.Value I Y) (v : I → Y) (l : List I) {x : S.Address}
    (hx : ∀ j, A.cell j ≠ x) : (sliceEntries A l v).dlookup x = none := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sliceEntries, List.map_cons, List.dlookup_cons_ne _ _ (Ne.symm (hx i))]
    exact ih

/-- **A slice write is the overlay of its entries**, over any list covering the indices. -/
theorem overlay_slice (A : Slice S.Value I Y) {l : List I} (hl : ∀ j, j ∈ l) (v : I → Y)
    (T : S.Table) : overlay (sliceEntries A l v) T = A.write T v := by
  funext x
  by_cases hx : ∃ j, A.cell j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [Slice.at_cell, overlay, dlookup_slice A v l j (hl j), Option.getD_some]
  · rw [Slice.miss _ _ _ (not_exists.mp hx), overlay,
      dlookup_slice_none A v l (not_exists.mp hx), Option.getD_none]

end Slices

/-- **The patch cells of `Switch.initial`**: outer bank, inner bank, matrix cells. -/
def patchEntries (lg : List S.G) (li : List S.Index) (k : S.First) (z : S.Masks)
    (M : S.G → P.RowPub) (K : S.Keys) : List (Σ x : S.Address, S.Value x) :=
  sliceEntries (outerBank z) li (prescribe k z K).2 ++
    sliceEntries (innerBank k) li (prescribe k z K).1 ++ sliceEntries S.matrices lg M

/-- **The patched table of the first packet is the overlay of `patchEntries`.** -/
theorem overlay_patch {lg : List S.G} {li : List S.Index} (hg : ∀ j, j ∈ lg) (hi : ∀ j, j ∈ li)
    (k : S.First) (z : S.Masks) (M : S.G → P.RowPub) (K : S.Keys) (T : S.Table) :
    overlay (patchEntries lg li k z M K) T = Shape.program k z (S.matrices.write T M) K := by
  rw [patchEntries, overlay_append, overlay_append, overlay_slice _ hg, overlay_slice _ hi,
    overlay_slice _ hi]
  rfl

end QromOT.BatchOT.Grouped.Lattice.Certified
