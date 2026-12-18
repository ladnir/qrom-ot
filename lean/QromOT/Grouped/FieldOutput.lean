import QromOT.Grouped.ShortMatrix
import QromOT.Concrete.Field64

/-! # Short output seeds over the benchmark field

One uniform field element per 64 outputs. The transpose of the random
block returns all 64 polynomial-basis coefficients of a sum of products.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.FieldOutput
open Field64 ShortMatrix FS.Growing.Matrix Finset
open scoped Classical
set_option maxHeartbeats 650000

abbrev Words (b : ℕ) := Fin b → F64
variable {b : ℕ}

def word (w : Bits (b*64)) (i : Fin b) :=
  ofBits fun j => w (finProdFinEquiv (i,j))

def eval (z : Words b) : Bits (b*64) →ₗ[ZMod 2] Bits 64 where
  toFun w := ofBits.symm (∑ i, z i * word w i)
  map_add' w v := by
    have e (i) : word (w+v) i = word w i + word v i :=
      map_add ofBits (fun j => w (finProdFinEquiv (i,j))) (fun j => v (finProdFinEquiv (i,j)))
    simp [e,mul_add,sum_add_distrib]
  map_smul' a w := by
    have e (i) : word (a • w) i = a • word w i :=
      map_smul ofBits a (fun j => w (finProdFinEquiv (i,j)))
    simp [e,← smul_sum]

def matrix (z : Words b) : Seed (b*64) 64 :=
  fun i => eval z (Pi.single i 1)

theorem transpose (z : Words b) (w : Bits (b*64)) :
    Ut (matrix z) w = eval z w := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : Bits (b*64)) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hw]
  simp only [map_sum,map_smul]
  rfl

theorem uniform (b : ℕ) : Uniform (matrix (b := b)) := by
  intro w hw y
  have h : ∃ i, word w i ≠ 0 := by
    by_contra! hn
    apply hw
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact congrFun (ofBits.injective ((hn i).trans (map_zero ofBits).symm)) k
  obtain ⟨i,hi⟩ := h
  let L : Words b →+ Bits 64 :=
    { toFun := fun z => eval z w
      map_zero' := by simp [eval]
      map_add' := by intro z v; simp [eval, add_mul, sum_add_distrib] }
  have hon : Function.Surjective L := by
    intro x
    refine ⟨Pi.single i (ofBits x / word w i),?_⟩
    change ofBits.symm (∑ j, (Pi.single i (ofBits x / word w i) : Words b) j * word w j) = x
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [Pi.single_eq_same,div_mul_cancel₀ _ hi,LinearEquiv.symm_apply_apply]
    · intro j _ hj
      simp [hj]
  simp_rw [transpose]
  have hf := OutputMap.card_fiber_mul L hon y
  rw [show Fintype.card (Bits 64) = 2^64 by simp [Bits]] at hf
  exact hf

/-- The extra part of row 64i+j consists of the coefficients of
the i-th seed word multiplied by X^j in the polynomial basis. -/
theorem row (z : Words b) (i : Fin b) (j : Fin 64) :
    matrix z (finProdFinEquiv (i,j)) =
      ofBits.symm (z i * AdjoinRoot.root poly64 ^ (j : ℕ)) := by
  let w : Bits (b*64) := Pi.single (finProdFinEquiv (i,j)) 1
  have hw (k : Fin b) : word w k = if k = i then polyBasis j else 0 := by
    unfold word
    by_cases hk : k = i
    · subst k
      simp only [ite_true]
      rw [ofBits_apply,polyBasis_apply,sum_eq_single_of_mem j (mem_univ _)]
      · simp [w]
      · intro l _ hl
        simp [w,hl]
    · rw [ite_eq_right hk, ← map_zero ofBits]
      congr 1
      funext l
      simp [w,hk]
  change ofBits.symm (∑ k, z k * word w k) = _
  simp [hw,mul_ite,polyBasis_apply]

def family (b : ℕ) : OutputFamily (b*64) 64 (Words b) :=
  ShortMatrix.family matrix (uniform b)

def output128 : OutputFamily 128 64 (Words 2) := family 2
def output256 : OutputFamily 256 64 (Words 4) := family 4

end QromOT.BatchOT.Grouped.FieldOutput
