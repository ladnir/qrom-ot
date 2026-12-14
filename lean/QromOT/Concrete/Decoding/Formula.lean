module

public import QromOT.Concrete.Instance

/-!
# The decoding failure bound: the formula and the pair interface

Stream 2 proves `Instance.DecBound (decFormula t)` for every `t > 0`, and
`decFormula (468 / 100000) ≤ 2⁻⁶⁸`. This file fixes the definitions shared by the proof files.
It is the interface between them: its statements change only by a decision of stream 2.

The unscaled noise of coordinate `k` of an honest decryption (`rowNoise`, `RowDecode.noise / 2880`)
is `[eᵀy]_k + E_V,k / 8 − [sᵀ E_H]_k / 360`. Decoding fails only if two coordinates `k ≠ l` have
`|n| ≥ q/4`, hence `σ₁ n_k + σ₂ n_l ≥ q/2` for some signs. The exponential moment of
`σ₁ n_k + σ₂ n_l` is bounded by `pairMgf t` (`PairBound`, proved in `Noise.lean`); the union over
rows, pairs and signs with Chernoff gives `decFormula t` (`Bound.lean`).

## Main definitions

* `cm m x`: `sinh(m x / 2) / (m x / 2)` (`1` at `0`), an upper bound for the moment generating
  function at `±x` of the centred uniform law on `m` consecutive points of step `1`.
* `gy t = cm 133 t`: the tape coefficient; `gM M t`: the rounding error `rerr M z j / M` for
  uniform `z` and `j`, at either sign.
* `jsq g t = (3 + 4 g(t)² + g(2t)²) / 8`: the paper's `J_g(t)²`.
* `pairMgf t`, `decFormula t`: the bound on one pair, and the whole bound.
* `rowNoise`, `PairBound t`: the unscaled noise of one row, and the pair moment bound.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.DecBound

open Finset Cslib Cslib.Probability.PMF
open QromOT.BatchOT.Ring512 (q R)
open QromOT.BatchOT.Instance
open scoped BigOperators

/-- `sinh(m x / 2) / (m x / 2)`, and `1` at `x = 0`. It is even in `x`, and bounds the moment
generating function at `x` of the uniform law on `{-(m-1)/2, …, (m-1)/2}` (step `1`). -/
def cm (m : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else 2 * Real.sinh (m * x / 2) / (m * x)

/-- The tape coefficient, uniform on `{-66, …, 66}`. -/
def gy (t : ℝ) : ℝ := cm 133 t

/-- The rounding error `rerr M z j / M` for uniform `z ∈ ℤ_q` and `j ∈ Fin M`, at `±t`: it is
`(j − M/2)/M + W/M` with `W` uniform on `{-(q-1)/2, …, (q-1)/2}`; the first part has mean
`-1/(2M)`, which `exp (t / (2M))` covers at either sign. -/
def gM (M : ℕ) (t : ℝ) : ℝ :=
  Real.exp (t / (2 * M)) * cm q (t / M) * cm M (t / M)

/-- The paper's `J_g(t)²`: the squared `L²` norm of `φ(t(±Y ± Y'))`, `φ(x) = (1 + cosh x)/2`. -/
def jsq (g : ℝ → ℝ) (t : ℝ) : ℝ := (3 + 4 * g t ^ 2 + g (2 * t) ^ 2) / 8

/-- The bound on the exponential moment of `σ₁ n_k + σ₂ n_l`: `J_{g_y}^1536 J_{g_360}^1024 g_8²`. -/
def pairMgf (t : ℝ) : ℝ := jsq gy t ^ 768 * jsq (gM 360) t ^ 512 * gM 8 t ^ 2

/-- The decoding failure bound at `t`: rows, pairs and signs, times Chernoff. -/
def decFormula (t : ℝ) : ℝ :=
  4 * 169 * (Nat.choose 281 2 : ℝ) * Real.exp (-(t * q / 2)) * pairMgf t

/-- The unscaled noise of coordinate `k` of branch `a` of one row, for setup `A`, head offset
`D_U`, branch offset `D`, key coins `kc` and encryption coins `ec`: `RowDecode.noise / 2880`. -/
def rowNoise (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (D : Fin 281 → ZMod q)
    (kc : KeyCoins) (ec : EncCoins) (a : ZMod 2) (k : Fin 281) : ℝ :=
  (RowDecode.noise A DU (secret kc) (ternVec kc.2) D ec.1 ec.2.1 (tailCoins ec a) k : ℝ) / 2880

/-- **The pair moment bound** at `t`: for every setup `A`, branch `a`, distinct coordinates and
signs, the exponential moment of `t (σ₁ n_k + σ₂ n_l)`, over uniform `D_U` and `D` and honest key
and encryption coins, is at most `pairMgf t`. -/
def PairBound (t : ℝ) : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 2) R) (a : ZMod 2) (k l : Fin 281), k ≠ l →
    ∀ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      (𝔼 DU : Fin 2 → R, 𝔼 D : Fin 281 → ZMod q,
        average keyLaw fun kc => average (uniformOfFintype EncCoins) fun ec =>
          Real.exp (t * (σ₁ * rowNoise A DU D kc ec a k + σ₂ * rowNoise A DU D kc ec a l))) ≤
        pairMgf t

/-- A constant factor on the left comes out of an average (used by `Bound.lean` and
`Noise.lean`). -/
theorem average_const_mul {X : Type} [Fintype X] (p : PMF X) (f : X → ℝ) (c : ℝ) :
    average p (fun x => c * f x) = c * average p f := by
  simp only [average, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

end QromOT.BatchOT.DecBound
