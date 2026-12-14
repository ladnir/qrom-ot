module

public import QromOT.Concrete.Decoding.Bound
public import QromOT.Concrete.Decoding.Noise
public import QromOT.Concrete.Decoding.Numerics

/-!
# The decoding failure bound at `batch169`

The honest decoding failure probability of `batch169` is below `2⁻⁶⁹`: `Instance.DecBound
(2 ^ (-69 : ℤ))`, and hence also the first milestone's constant `2⁻⁶⁸`. It is `decFormula t` at
`t = 0.00468`, whose value is `2^-69.2754`.

`Instance.DecBound` counts the receiver's chosen branch only: one decryption per row, 169 in all.
The paper's `2^-68.277` (`sections/ot-batch-security.tex`) is a union over both branches of every
row, 338 decryptions. The same formula at 169 branches is `2^-69.275`, which is what is proved
here.

## Proof map

* `Formula`: the shared definitions `cm`, `gy`, `gM`, `jsq`, `pairMgf`, `decFormula`, `rowNoise`
  and the pair interface `PairBound`.
* `Moment`: one-variable moment facts (Chernoff, the centred uniform and `CBD₁` moment generating
  functions, the one-edge bound `edge_norm_le`).
* `Matching`: the matching bound (Finner's inequality for a properly 2-edge-coloured 2-regular
  graph) and the 2-colouring of the shift graph on `ℤ/512`.
* `Rounding`: the law of the rounding error of `Q_M` for uniform input, and its moment bound `gM`.
* `Bilinear`: the joint moment of two coordinates of a negacyclic inner product with `CBD₁`
  multipliers, `J_g(|t|)` per edge.
* `Noise`: the pair moment bound `pairBound : PairBound t` for every `t > 0`.
* `Bound`: the union over rows, pairs and signs with Chernoff,
  `decBound_of_pairBound : PairBound t → DecBound (decFormula t)`.
* `Numerics`: `decFormula (468 / 100000) ≤ 2⁻⁶⁹` by rational bounds.

## Main results

* `decBound_mono`: `DecBound` is monotone in its bound.
* `decBound_batch169`: `Instance.DecBound (2 ^ (-69 : ℤ))`.
* `decBound_batch169_68`: `Instance.DecBound (2 ^ (-68 : ℤ))`.
-/

@[expose] public section

namespace QromOT.BatchOT.DecBound

/-- `DecBound` is monotone in its bound. -/
theorem decBound_mono {a b : ℝ} (hab : a ≤ b) (h : Instance.DecBound a) : Instance.DecBound b :=
  fun c μ other => (h c μ other).trans hab

/-- **The honest decoding failure bound at `batch169`**: below `2⁻⁶⁹`. -/
theorem decBound_batch169 : Instance.DecBound (2 ^ (-69 : ℤ)) :=
  decBound_mono decFormula_le_69 (decBound_of_pairBound (by norm_num) (pairBound (by norm_num)))

/-- The first milestone's constant, `2⁻⁶⁸`. -/
theorem decBound_batch169_68 : Instance.DecBound (2 ^ (-68 : ℤ)) :=
  decBound_mono (by norm_num) decBound_batch169

end QromOT.BatchOT.DecBound
