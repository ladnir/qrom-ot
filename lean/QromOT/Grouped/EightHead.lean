module

public import QromOT.Grouped.EightExceptional

/-! # A collision of rounded heads forces balanced products on good matrices -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Cslib
open scoped Classical
set_option maxHeartbeats 640000

private theorem arithmetic (x y j k t : ℤ) (hj : 0 ≤ j) (hk : 0 ≤ k) (h₁ : j < 154)
    (h₂ : k < 154) (e : (154*x + (j-77) + 10806) / 21613 -
      (154*y + (k-77) + 10806) / 21613 = 154*t) :
    |x-y-21613*t| ≤ 141 := by
  rw [abs_le]
  have hx := Int.emod_nonneg (154*x+(j-77)+10806) (by decide : (21613:ℤ) ≠ 0)
  have hy := Int.emod_nonneg (154*y+(k-77)+10806) (by decide : (21613:ℤ) ≠ 0)
  have lx := Int.emod_lt_of_pos (154*x+(j-77)+10806) (by decide : (0:ℤ) < 21613)
  have ly := Int.emod_lt_of_pos (154*y+(k-77)+10806) (by decide : (0:ℤ) < 21613)
  rw [Int.emod_def] at hx hy lx ly
  constructor <;> linarith

theorem close (x y : ZMod q) (j k : Fin 154)
    (e : Rounding.Q 154 x j = Rounding.Q 154 y k) :
    ∃ z : ℤ, |z| ≤ 141 ∧ x-y = z := by
  unfold Rounding.Q at e
  replace e := e.symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  obtain ⟨t,ht⟩ := e
  refine ⟨_,arithmetic x.val y.val j.val k.val t (by omega) (by omega) (by omega)
    (by omega) ht,?_⟩
  push_cast
  rw [show (21613:ZMod q) = 0 by decide,zero_mul,sub_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

abbrev Noise := Fin 512 → Fin 154

def columnHead (a y : Triple) (offset : R) (r : Noise) :=
  Rounding.Qvec 154 (inner a y + offset).coeffs r

private theorem close_column (a x y : Triple) (offset : R) (r t : Noise)
    (e : columnHead a x offset r = columnHead a y offset t) :
    Small 141 (inner a (x-y)) := by
  intro i
  obtain ⟨z,hz,he⟩ := close _ _ _ _ (congrFun e i)
  refine ⟨z,hz,?_⟩
  rw [show inner a (x-y) = (inner a x + offset) - (inner a y + offset) from by
    simp [inner,mul_sub,Finset.sum_sub_distrib]]
  exact he

abbrev HeadCoins := Noise × Noise

/-- Two polynomials in increasing coefficient order. -/
def head (A : Matrix) (offset : R × R) (y : Triple) (r : HeadCoins) : Head :=
  fun i =>
    let j := (finSumFinEquiv : Fin 512 ⊕ Fin 512 ≃ Fin 1024).symm i
    Sum.elim (fun l => (columnHead A.1 y offset.1 r.1 l))
      (fun l => (columnHead A.2 y offset.2 r.2 l)) j

theorem on_collision (A : Matrix) (good : ¬ Exceptional A) (offset : R × R)
    (x y : Triple) (hx : ∀ i, Small 102 (x i)) (hy : ∀ i, Small 102 (y i))
    (ne : x ≠ y) (r t : HeadCoins) (he : head A offset x r = head A offset y t) :
    Balanced (product x) (product y) := by
  apply balanced_of_small A good x y ne
  · intro i l
    obtain ⟨a,ha,ea⟩ := hx i l
    obtain ⟨b,hb,eb⟩ := hy i l
    refine ⟨a-b,by rw [abs_le] at ha hb ⊢; omega,?_⟩
    change (x i).coeffs l - (y i).coeffs l = _
    rw [ea,eb,Int.cast_sub]
  · apply close_column _ _ _ offset.1 r.1 t.1
    funext i
    have e := congrFun he (finSumFinEquiv (Sum.inl i : Fin 512 ⊕ Fin 512))
    simp only [head,Equiv.symm_apply_apply] at e
    exact e
  · apply close_column _ _ _ offset.2 r.2 t.2
    funext i
    have e := congrFun he (finSumFinEquiv (Sum.inr i : Fin 512 ⊕ Fin 512))
    simp only [head,Equiv.symm_apply_apply] at e
    exact e

end QromOT.BatchOT.Grouped.Eight.Ring
