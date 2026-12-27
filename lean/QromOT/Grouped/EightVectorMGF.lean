import QromOT.Grouped.EightSchur

/-! # Determinant bound for an independent finite vector -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix
open scoped Classical
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

def normSq (x : I → ℝ) := ∑ i, (x i)^2

def score (v : ℝ) (P : Matrix I I ℝ) (x : I → ℝ) := (normSq x - energy P x)/(2*v)

def moment [DecidableEq I] (w x : Ω → ℝ) (v : ℝ) (P : Matrix I I ℝ) :=
  ∑ y : I → Ω, (∏ i, w (y i)) * exp (score v P (x ∘ y))

theorem moment_equiv [DecidableEq I] [DecidableEq J] (w x : Ω → ℝ) (v : ℝ) (P : Matrix J J ℝ) (e : I ≃ J) :
    moment w x v (P.submatrix e e) = moment w x v P := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Ω)) _ _ fun y => ?_
  have he : ∀ i, (e.arrowCongr (Equiv.refl Ω)) y (e i) = y i := by
    intro i; simp
  congr 1
  · exact Fintype.prod_equiv e _ _ fun i => by rw [he]
  apply congrArg exp
  unfold score
  apply congrArg (· / (2*v))
  apply congrArg₂ (· - ·)
  · exact Fintype.sum_equiv e _ _ fun i => by simp only [Function.comp_apply,he]
  · simp only [energy,dotProduct,mulVec,submatrix_apply,Function.comp_apply]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [he]
    congr 1
    exact Fintype.sum_equiv e _ _ fun j => by rw [he]

variable {w x : Ω → ℝ} {v : ℝ} {P : Matrix (Option I) (Option I) ℝ}

theorem score_sum (hv : 0 < v) (h : Proxy w x v) (hp : P.PosDef) (hd : P none none ≤ 1)
    (z : I → ℝ) :
    (∑ i, w i * exp (score v P (cons (x i) z))) ≤
      exp (score v (schur P) z) / √(P none none) := by
  let a := P none none
  let d := (1-a)/(2*v)
  let c := -cross P z / v
  have ha : 0 < a := hp.diag_pos
  have had : 1-2*v*d = a := by unfold d; field_simp; ring
  have hd' : 0 ≤ d := div_nonneg (sub_nonneg.mpr hd) (by positivity)
  have t := h.quadratic hd' c (by rwa [had])
  rw [had] at t
  have E (y : ℝ) : score v P (cons y z) =
      score v (cut P) z + (d*y^2 + c*y) := by
    unfold score
    rw [energy_cons hp,show normSq (cons y z) = y^2 + normSq z by
      simp [normSq,Fintype.sum_option,cons]]
    unfold d c a
    field_simp
    ring
  simp only [E,exp_add (score _ _ _),mul_left_comm (w _) (exp (score _ _ _)),← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left t (exp_pos _).le) ?_
  rw [← mul_div_assoc,← exp_add]
  apply le_of_eq
  congr 2
  unfold score
  rw [energy_schur hp]
  unfold c a
  have ha' : 0 < P none none := ha
  field_simp
  ring

theorem moment_step [DecidableEq I] (hv : 0 < v) (hw : ∀ i, 0 ≤ w i) (h : Proxy w x v)
    (hp : P.PosDef) (hd : P none none ≤ 1) :
    moment w x v P ≤ moment w x v (schur P) / √(P none none) := by
  let e : Ω × (I → Ω) ≃ (Option I → Ω) := (Equiv.piOptionEquivProd (α:=I) (β:=fun _ => Ω)).symm
  unfold moment
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm,Finset.sum_div]
  refine sum_le_sum fun y _ => ?_
  have E (i : Ω) : x ∘ e (i,y) = cons (x i) (x ∘ y) := by
    ext (_|j) <;> rfl
  have F (i : Ω) : (∏ j, w (e (i,y) j)) = w i * ∏ j, w (y j) := by
    rw [Fintype.prod_option]; rfl
  simp only [F,E,mul_comm (w _) (∏ j, w (y j)),mul_assoc,← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (score_sum hv h hp hd _) (prod_nonneg fun _ _ => hw _)

private def Claim (w x : Ω → ℝ) (v : ℝ) (I : Type) [Fintype I] :=
  ∀ [DecidableEq I] (A : Matrix I I ℝ), A.PosDef → (∀ i, A i i ≤ 1) →
    moment w x v A ≤ 1 / √A.det

theorem vector_bound (hv : 0 < v) (hw : ∀ i, 0 ≤ w i) (h : Proxy w x v)
    (I : Type) [Fintype I] [iD : DecidableEq I] (A : Matrix I I ℝ)
    (hp : A.PosDef) (hd : ∀ i, A i i ≤ 1) :
    moment w x v A ≤ 1 / √A.det := by
  suffices H : Claim w x v I from H A hp hd
  refine Fintype.induction_empty_option (P := Claim w x v) ?_ ?_ ?_ I
  · intro I J _ e ih
    let := Fintype.ofEquiv J e.symm
    intro _ A hA hD
    classical
    unfold Claim at ih
    rw [← moment_equiv w x v A e,← Matrix.det_submatrix_equiv_self e A]
    exact ih _ (hA.submatrix e.injective) (fun i => hD (e i))
  · intro _ A _ _
    simp [moment,score,normSq,energy,dotProduct]
  · intro I _ ih
    classical
    let d : DecidableEq (Option I) := inferInstance
    intro d' A hA hD
    have eq : d' = d := Subsingleton.elim _ _
    subst d'
    unfold Claim at ih
    have diag (i : I) : schur A i i ≤ 1 := by
      have E : A (some i) none = A none (some i) := by
        simpa using hA.isHermitian.apply none (some i)
      simp only [schur,cut,submatrix_apply,of_apply,E]
      exact (sub_le_self _ (div_nonneg (mul_self_nonneg _) hA.diag_pos.le)).trans (hD _)
    have ha : 0 < A none none := hA.diag_pos
    refine (moment_step hv hw h hA (hD none)).trans ?_
    refine (div_le_div_of_nonneg_right (ih _ (schur_pos hA) diag) (by positivity)).trans ?_
    rw [det_schur hA,Real.sqrt_mul ha.le,div_div, mul_comm (√_)]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
