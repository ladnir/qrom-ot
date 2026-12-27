import QromOT.Grouped.EightQuadraticMGF
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.Spectrum

/-! # Eliminating a scalar coordinate from a positive quadratic form -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix
variable {I : Type} [Fintype I]

def energy (P : Matrix I I ℝ) (x : I → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def cut (P : Matrix (Option I) (Option I) ℝ) : Matrix I I ℝ :=
  P.submatrix some some

def cross (P : Matrix (Option I) (Option I) ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, P none (some i) * x i

def schur (P : Matrix (Option I) (Option I) ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => cut P i j - P (some i) none * P none (some j) / P none none

def cons {Ω : Type} (a : Ω) (x : I → Ω) (i : Option I) : Ω := i.elim a x

variable {P : Matrix (Option I) (Option I) ℝ}

theorem energy_cons (h : P.PosDef) (a : ℝ) (x : I → ℝ) :
    energy P (cons a x) = P none none * a^2 + 2 * a * cross P x + energy (cut P) x := by
  have hs (i : I) : P (some i) none = P none (some i) := by
    simpa using h.isHermitian.apply none (some i)
  simp only [energy, dotProduct,mulVec,Fintype.sum_option,cons,Option.elim_none,
    Option.elim_some,cut,submatrix_apply,hs,cross,mul_add,sum_add_distrib]
  have E : ∑ i, x i * (P none (some i) * a) = a * ∑ i, P none (some i) * x i := by
    rw [mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [E]
  ring

theorem energy_schur (h : P.PosDef) (x : I → ℝ) :
    energy (schur P) x = energy (cut P) x - (cross P x)^2 / P none none := by
  have hs (i : I) : P (some i) none = P none (some i) := by
    simpa using h.isHermitian.apply none (some i)
  simp only [energy, dotProduct,mulVec,schur,of_apply,hs,cross, sub_mul,sum_sub_distrib,mul_sub]
  rw [sq,sum_mul,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem schur_pos (h : P.PosDef) : (schur P).PosDef := by
  have ha : 0 < P none none := h.diag_pos
  have hs (i j : Option I) : P i j = P j i := by
    simpa using h.isHermitian.apply j i
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [conjTranspose_apply,star_trivial,schur,of_apply,cut,submatrix_apply]
    rw [hs (some j) (some i),hs (some j) none,hs (some i) none,mul_comm]
  · intro x hx
    let y := cons (-cross P x / P none none) x
    have hy : y ≠ 0 := fun e => hx (funext fun i => congrFun e (some i))
    have hy' : 0 < energy P y := by simpa [energy] using h.dotProduct_mulVec_pos hy
    rw [star_trivial]
    change 0 < energy (schur P) x
    unfold y at hy'
    rw [energy_cons h] at hy'
    rw [energy_schur h]
    convert hy' using 1
    field_simp
    ring

theorem det_schur [DecidableEq I] (h : P.PosDef) :
    P.det = P none none * (schur P).det := by
  let e : Unit ⊕ I ≃ Option I := (Equiv.sumComm Unit I).trans (Equiv.optionEquivSumPUnit I).symm
  let A : Matrix Unit Unit ℝ := .of fun _ _ => P none none
  let B : Matrix Unit I ℝ := .of fun _ j => P none (some j)
  let C : Matrix I Unit ℝ := .of fun i _ => P (some i) none
  let a : Matrix Unit Unit ℝ := .of fun _ _ => (P none none)⁻¹
  have ha : P none none ≠ 0 := (h.diag_pos).ne'
  let : Invertible A := ⟨a, by ext; simp [Matrix.mul_apply,A,a,ha],
    by ext; simp [Matrix.mul_apply,A,a,ha]⟩
  have eq : P.submatrix e e = fromBlocks A B C (cut P) := by
    ext (i|i) (j|j) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e P,eq,det_fromBlocks₁₁,det_unique]
  change P none none * (cut P - C * a * B).det = _
  congr 2
  ext i j
  simp [schur,C,a,B,Matrix.mul_apply]
  ring

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
