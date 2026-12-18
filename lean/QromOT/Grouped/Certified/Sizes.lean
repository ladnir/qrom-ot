import QromOT.Grouped
import QromOT.Regev.Sizes

/-! # W1: uniform unary size programs and polynomial bounds for the grouped instance

Every size function used by `shape k` and by the four-way oracle encoding is computable in
polynomial time from the unary security parameter (`GrowthTime.U encUnary`), in the style of
`FS.Growing.n_ppt`, and hence polynomially bounded.

Interface (namespace `QromOT.BatchOT.Grouped.Lattice.FourWay`):

* `rawRows_ppt`, `count_ppt`, `patterns_ppt`, `digestSize_ppt`, `answerSize_ppt`,
  `checkSize_ppt` (the check column width `Check.size (rawRows k) (count k)`), `padSize_ppt`
  (`n k * 2`), `saltSize_ppt` (`2 * k`), `outIndex_ppt`/`checkIndex_ppt` (`⌈log₂ n k⌉`,
  `⌈log₂ count k⌉`).
* The label: the grouped instance uses the binary `FS.Growing.label` unchanged, whose unary
  program is `FS.Growing.label_ppt`. It goes through the *binary* `rows k = n k + k`, not the
  grouped `rawRows k = n k + n k`: `label_eq : label k = 3 * k + 7`, `rawRows_eq`.
  The existing `FS.Growing.{n,tail,label,keySize,aSize,kcSize,ecSize,uSize,vSize}_ppt` are reused.
* `ppt_bound`: unary polynomial time implies `PolynomiallyBounded`; the `*_poly` lemmas.
* Answer widths: `answerSize k` bounds every answer of the four-way oracle (checked here):
  `labelPair_le_answerSize` (pad answers, `2 * label k`), `digestSize_le_answerSize` (first, bind
  and challenge answers), and the direct summands (`aSize`, `keySize`, `n k * 2`, the check grid,
  `tail k`, one tag bit, `n k ≤ n k * 2` for outputs).
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.FourWay

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing FS.Asym

theorem rawRows_ppt : GrowthTime.U encUnary rawRows := unary_add' n_ppt n_ppt

theorem count_ppt : GrowthTime.U encUnary count :=
  unary_mul' (const 6)
    (unary_add' (unary_add' id' (const 5)) (unary_mul' (const 2) rawRows_ppt))

theorem patterns_ppt : GrowthTime.U encUnary patterns :=
  unary_add' (unary_mul' (const 2) id')
    (unary_mul' (unary_mul' (unary_mul' label_ppt (const 2)) (const 4)) n_ppt)

theorem digestSize_ppt : GrowthTime.U encUnary digestSize :=
  unary_add' id' (unary_add' (unary_add' id' patterns_ppt) (const 4))

/-- The width of one check column, `Check.size (rawRows k) (count k)`. -/
theorem checkSize_ppt : GrowthTime.U encUnary (fun k => Check.size (rawRows k) (count k)) :=
  unary_add' (unary_add' rawRows_ppt count_ppt) (const 1)

theorem answerSize_ppt : GrowthTime.U encUnary answerSize :=
  unary_add' (unary_add' (unary_add' (unary_add' (unary_add' aSize_ppt keySize_ppt)
    (unary_mul' n_ppt (const 2))) (unary_mul' count_ppt checkSize_ppt)) tail_ppt) (const 1)

theorem padSize_ppt : GrowthTime.U encUnary (fun k => n k * 2) := unary_mul' n_ppt (const 2)

theorem saltSize_ppt : GrowthTime.U encUnary (fun k => 2 * k) := unary_mul' (const 2) id'

theorem outIndex_ppt : GrowthTime.U encUnary (fun k => Nat.clog 2 (n k)) :=
  (unary_clog_const 2).comp n_ppt

theorem checkIndex_ppt : GrowthTime.U encUnary (fun k => Nat.clog 2 (count k)) :=
  (unary_clog_const 2).comp count_ppt

/-! ### Closed forms -/

theorem rawRows_eq (k : ℕ) : rawRows k = 2 * k + 2 := by
  simp only [rawRows, n]; omega

/-- The label goes through the binary row count `rows k = n k + k`. -/
theorem label_eq (k : ℕ) : label k = 3 * k + 7 := by
  simp only [label, FS.Growing.tail, rows, n]; omega

theorem count_eq (k : ℕ) : count k = 30 * k + 54 := by
  simp only [count, rawRows, n]; omega

/-! ### Polynomial bounds -/

/-- A unary program for a size function bounds it polynomially. -/
theorem ppt_bound {g : ℕ → ℕ} (h : ComputableInPolyTime g encUnary encUnary) :
    PolynomiallyBounded g := by
  apply PolyBounded.polynomiallyBounded
  change PolyBounded (fun a : ℕ => a) (fun a => g a)
  simpa only [encUnary_apply, List.length_replicate] using h.polyBounded_length

theorem rawRows_poly : PolynomiallyBounded rawRows := ppt_bound rawRows_ppt
theorem count_poly : PolynomiallyBounded count := ppt_bound count_ppt
theorem patterns_poly : PolynomiallyBounded patterns := ppt_bound patterns_ppt
theorem digestSize_poly : PolynomiallyBounded digestSize := ppt_bound digestSize_ppt
theorem answerSize_poly : PolynomiallyBounded answerSize := ppt_bound answerSize_ppt
theorem label_poly : PolynomiallyBounded label := ppt_bound label_ppt

/-! ### `answerSize` bounds every answer -/

theorem ten_le_width (k : ℕ) : 10 ≤ width k := by unfold width; omega

theorem samples_ge (k : ℕ) : 10 * (k + 2) ≤ samples k := by
  have := ten_le_width k
  unfold samples n
  nlinarith

theorem keySize_ge (k : ℕ) : 100 * (k + 2) ≤ keySize k := by
  have := ten_le_width k
  have := samples_ge k
  unfold keySize
  nlinarith

theorem aSize_ge (k : ℕ) : 100 * (k + 1) * (k + 2) ≤ aSize k := by
  have := keySize_ge k
  unfold aSize n
  nlinarith

theorem le_answerSize_aSize (k : ℕ) : aSize k ≤ answerSize k := by unfold answerSize; omega
theorem le_answerSize_keySize (k : ℕ) : keySize k ≤ answerSize k := by unfold answerSize; omega
theorem le_answerSize_pad (k : ℕ) : n k * 2 ≤ answerSize k := by unfold answerSize; omega
theorem le_answerSize_n (k : ℕ) : n k ≤ answerSize k := by unfold answerSize; omega
theorem le_answerSize_check (k : ℕ) :
    count k * Check.size (rawRows k) (count k) ≤ answerSize k := by unfold answerSize; omega
theorem le_answerSize_tail (k : ℕ) : tail k ≤ answerSize k := by unfold answerSize; omega
theorem one_le_answerSize (k : ℕ) : 1 ≤ answerSize k := by unfold answerSize; omega

/-- Pad answers are two labels. -/
theorem labelPair_le_answerSize (k : ℕ) : 2 * label k ≤ answerSize k := by
  have h := aSize_ge k
  have hl := label_eq k
  have : aSize k ≤ answerSize k := le_answerSize_aSize k
  nlinarith

/-- Digest answers (`first`, `bind`, `challenge`) fit, since `digestSize` is quadratic with a
small constant while `aSize` alone is at least `100 (k+1)(k+2)`. -/
theorem digestSize_le_answerSize (k : ℕ) : digestSize k ≤ answerSize k := by
  have h := aSize_ge k
  have : aSize k ≤ answerSize k := le_answerSize_aSize k
  have hd : digestSize k = 24 * k * k + 84 * k + 60 := by
    simp only [digestSize, patterns, label, FS.Growing.tail, rows, n]; ring_nf
  rw [hd]
  nlinarith

end QromOT.BatchOT.Grouped.Lattice.FourWay
