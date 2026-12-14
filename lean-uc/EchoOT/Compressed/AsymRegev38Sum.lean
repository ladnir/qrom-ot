import EchoOT.Compressed.AsymSizes38

/-! # Uniform binary summation over coefficient rows -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev sumRange (xs : List ℕ) : ℕ := xs.sum

theorem sumRange_ppt : ComputableInPolyTime sumRange (encList encNat) encNat := binary_sum

def dot {I : Type} (cnt : I → ℕ) (a b : I × ℕ → ℕ) (x : I) : ℕ :=
  sumRange ((List.range (cnt x)).map fun j => a (x,j) * b (x,j))

theorem dot_ppt {I : Type} {i : I ↪ List Bool} {cnt : I → ℕ} {a b : I × ℕ → ℕ}
    (hc : ComputableInPolyTime cnt i encUnary)
    (ha : ComputableInPolyTime a (encProd i encUnary) encNat)
    (hb : ComputableInPolyTime b (encProd i encUnary) encNat) :
    ComputableInPolyTime (dot cnt a b) i encNat :=
  sumRange_ppt.comp (mapWith (binary_mul' ha hb) id' (range.comp hc))

end EchoOT.BatchOT.FS.Growing38
