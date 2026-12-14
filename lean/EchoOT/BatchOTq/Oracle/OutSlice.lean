module

public import EchoOT.BatchOT.Model.Oracle

/-!
# The output-salt slices of the main table

The output hash of the main table is indexed by the output salt `ζ`: its addresses are
`⟨.out, (ζ, j, v, x)⟩`. The *slice* of `ζ` (`outSlice P ζ`) is the set of output-hash addresses
with salt `ζ`. Slices of distinct salts are disjoint (`outSlice_disjoint`), every address lies in at
most one slice (`outSlice_cover`), and only output-hash addresses lie in a slice
(`dom_eq_out_of_mem_outSlice`). So overwriting a slice leaves every other domain unchanged
(`piecewise_out`).

These are restated from `lean/EchoOT/BatchOT/Receiver/Games.lean` (`outSaltOf`, `outSlice`) and
`lean/EchoOT/BatchOT/Receiver/Proofs/Oracle.lean` (`outSlice_cover`, `piecewise_out`), whose
files are bound to the old execution model and are not copied.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT Finset

variable {P : Params}

/-- The output salt an address is indexed by, if any. -/
def outSaltOf : P.Addr → Option P.OutSalt
  | ⟨.out, (ζ, _)⟩ => some ζ
  | _ => none

variable (P) in
/-- The output-hash entries with salt `ζ`. -/
def outSlice (ζ : P.OutSalt) : Finset P.Addr := univ.filter fun a => outSaltOf a = some ζ

theorem mem_outSlice {ζ : P.OutSalt} {a : P.Addr} : a ∈ outSlice P ζ ↔ outSaltOf a = some ζ := by
  simp [outSlice]

/-- Every address lies in at most one slice. -/
theorem outSlice_cover (a : P.Addr) : (univ.filter fun ζ => a ∈ outSlice P ζ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun ζ hζ ζ' hζ' => ?_
  simp only [mem_filter, mem_univ, true_and, mem_outSlice] at hζ hζ'
  exact Option.some_injective _ (hζ.symm.trans hζ')

/-- Slices of distinct salts are disjoint. -/
theorem outSlice_disjoint : Pairwise (Function.onFun Disjoint (outSlice P)) := by
  intro ζ ζ' h
  refine Finset.disjoint_left.mpr fun a ha ha' => h ?_
  rw [mem_outSlice] at ha ha'
  exact Option.some_injective _ (ha.symm.trans ha')

/-- Only output-hash addresses lie in a slice. -/
theorem dom_eq_out_of_mem_outSlice {ζ : P.OutSalt} {a : P.Addr} (h : a ∈ outSlice P ζ) :
    a.1 = .out := by
  rw [mem_outSlice] at h
  rcases a with ⟨d, x⟩
  cases d <;> simp_all [outSaltOf]

/-- Overwriting a slice leaves every other domain unchanged. -/
theorem piecewise_out {d : Dom} (hd : d ≠ .out) (x : P.In d) (ζ : P.OutSalt) (U T : P.Table) :
    (outSlice P ζ).piecewise U T ⟨d, x⟩ = T ⟨d, x⟩ :=
  Finset.piecewise_eq_of_notMem _ _ _ fun h => hd (dom_eq_out_of_mem_outSlice h)

end EchoOT.BatchOTq
