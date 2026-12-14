module

public import Mathlib.Data.ZMod.Basic

/-!
# Relabelling a key per row by branch (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Proofs/Lattice.lean`, lines 43–59
(`selEquiv`): the equivalence that puts a key `Pᵢ` on branch `bᵢ` of a key pair and keeps the
overwritten key `K i bᵢ`. It is model-free. The rest of the source (`expect_sel`, the decoded games,
the reductions) is not copied: the passive lattice step of `lean-uc` uses `selEquiv` at the `PMF`
level (`EchoOT.BatchOTq.Passive.Key`), not through `expect_sel`. A new module name, so as not to
collide with other excerpts of the same source.
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive.Proofs

namespace Lattice

/-- `(P, K) ↦ (fun i a => if a = bᵢ then Pᵢ else K i a, fun i => K i bᵢ)`. -/
def selEquiv {ι X : Type} (b : ι → ZMod 2) :
    (ι → X) × (ι → ZMod 2 → X) ≃ (ι → ZMod 2 → X) × (ι → X) where
  toFun p := (fun i a => if a = b i then p.1 i else p.2 i a, fun i => p.2 i (b i))
  invFun q := (fun i => q.1 i (b i), fun i a => if a = b i then q.2 i else q.1 i a)
  left_inv p := by
    rcases p with ⟨Pk, K⟩
    refine Prod.ext (funext fun i => by simp) (funext fun i => funext fun a => ?_)
    by_cases h : a = b i
    · subst h; simp
    · simp [h]
  right_inv q := by
    rcases q with ⟨K, J⟩
    refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun i => by simp)
    by_cases h : a = b i
    · subst h; simp
    · simp [h]

end Lattice

end EchoOT.BatchOT.Passive.Proofs
