import EchoOT.Compressed.AsymKernel38

/-! # Fixed-width slices from a zero-extended random tape -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Asym Asym.Narrow Kernel

/-- Read exactly `t` bits even when the natural-number encoding omitted high zeros. -/
def slice (v : W) (s t : ℕ) := (List.range t).map fun j => v.getD (s+j) false

theorem slice_ppt {I : Type} {e : I ↪ W} {v : I → W} {s t : I → ℕ}
    (hv : ComputableInPolyTime v e encBits) (hs : ComputableInPolyTime s e encUnary) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => slice (v x) (s x) (t x)) e encBits :=
  listToBits.comp (mapWith (bitsGetDWithInput (hv.comp (fst e encUnary))
    (unary_add' (hs.comp (fst e encUnary)) (snd e encUnary)) false) id' (range.comp ht))

/-- Row-major partition of the uniform suffix. -/
def splitTapes (m t : ℕ) : Bits (m * t) ≃ (Fin m → Bits t) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

end EchoOT.BatchOT.FS.Growing38.Regev
