module

public import EchoOT.BatchOT.Passive.Steps
public import EchoOT.BatchOT.Model.Sound

/-!
# The output map is onto (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Proofs/Exact.lean`, lines 616–635
(`outOntoOfSound`). The rest of the source file (the exact steps of the old execution model) is
not copied.
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive.Proofs

open Finset
open scoped BigOperators

variable {P : Params}

/-- **`OutOntoOfSound`.** The rows of `B` come from `OutputMap.B`, which is onto. -/
theorem outOntoOfSound : OutOntoOfSound P := by
  intro S ab y
  obtain ⟨x, hx⟩ :=
    OutputMap.B_surjective S.blk S.proj (S.outSeedEquiv ab).1 (S.outSeedEquiv ab).2 y
  refine ⟨fun i => x (S.rowSplit i), funext fun j => ?_⟩
  rw [← hx]
  simp only [dot, S.outRow_eq]
  rw [Equiv.sum_comp S.rowSplit (fun k => OutputMap.B S.blk S.proj (S.outSeedEquiv ab).1
    (S.outSeedEquiv ab).2 (Pi.single k 1) j * x k)]
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (Pi.single k (x k) : Fin P.n ⊕ Fin S.s → ZMod 2) = x k • Pi.single k 1 := by
    ext m
    by_cases hm : m = k
    · subst hm; simp
    · simp [hm]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end EchoOT.BatchOT.Passive.Proofs
