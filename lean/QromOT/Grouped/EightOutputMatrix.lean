import QromOT.Grouped.ShortMatrix
import QromOT.Grouped.EightOracle
import QromOT.Concrete.Field64

/-! # Systematic output extraction with a seed of n bits

The surplus may exceed a word. Multiply in the full n-bit field, then
take the first d coordinates. Every nonzero parity has a uniform image. -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Schedule
open Module Finset ShortMatrix FS.Growing.Matrix
open scoped Classical
set_option maxHeartbeats 900000

variable {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)

def coordinates (hn : 0 < n) : Bits n ≃ₗ[ZMod 2] GaloisField 2 n :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [GaloisField.finrank 2 hn.ne',finrank_fintype_fun_eq_card,Fintype.card_fin])

def scale (hn : 0 < n) (hd : d ≤ n) (z : Bits n) : Bits n →ₗ[ZMod 2] Bits d where
  toFun w i := ((coordinates hn).symm (coordinates hn z * coordinates hn w)) (Fin.castLE hd i)
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp

def matrix (hn : 0 < n) (hd : d ≤ n) (z : Bits n) : FS.Growing.Matrix.Seed n d :=
  fun i => scale hn hd z (Pi.single i 1)

theorem transpose (z w : Bits n) :
    Ut (matrix hn hd z) w = scale hn hd z w := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : Bits n) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hw]
  simp only [map_sum,map_smul]
  rfl

theorem uniform : Uniform (matrix hn hd) := by
  intro w hw y
  let L : Bits n →+ Bits d :=
    { toFun := fun z => scale hn hd z w
      map_zero' := by ext i; simp [scale]
      map_add' := by intro z v; ext i; simp [scale, add_mul] }
  have hon : Function.Surjective L := by
    intro x
    let a : Bits n := Function.extend (Fin.castLE hd) x 0
    refine ⟨(coordinates hn).symm (coordinates hn a / coordinates hn w),?_⟩
    funext i
    change (coordinates hn).symm
      (coordinates hn ((coordinates hn).symm _) * coordinates hn w) (Fin.castLE hd i) = _
    rw [LinearEquiv.apply_symm_apply,div_mul_cancel₀ _ ((map_ne_zero_iff _ (coordinates hn).injective).mpr hw),
      LinearEquiv.symm_apply_apply]
    exact (Fin.castLE_injective hd).extend_apply x 0 i
  simp_rw [transpose]
  have hf := OutputMap.card_fiber_mul L hon y
  rw [show Fintype.card (Bits d) = 2^d by simp [Bits]] at hf
  exact hf

def output := ShortMatrix.family (matrix hn hd) (uniform hn hd)

variable {g : ℕ} (idx : (Fin n ⊕ Fin d) ≃ Fin g × Index)
def rows (z : Bits n) (j : Fin n) (i : Fin g × Index) : ZMod 2 :=
  (output hn hd).map z (Pi.single (idx.symm i) 1) j

theorem applies (z : Bits n) (j : Fin n) (x : Protocol.Rows (Fin g)) :
    pi0 (mix (rows hn hd idx z j) x) = (output hn hd).map z (pi0 ∘ x ∘ idx) j := by
  have hw : pi0 ∘ x ∘ idx =
      ∑ i, pi0 (x i) • (Pi.single (idx.symm i) 1 : (Fin n ⊕ Fin d) → ZMod 2) := by
    ext a
    simp [Finset.sum_apply,Pi.single_apply,Equiv.eq_symm_apply]
  rw [hw]
  simp only [mix,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,rows,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

end QromOT.BatchOT.Grouped.Eight.Schedule
