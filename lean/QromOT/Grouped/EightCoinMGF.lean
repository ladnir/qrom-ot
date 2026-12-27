import QromOT.Grouped.EightProjection

/-! # Single-coordinate moment bounds for the sampler -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000


def rate (t : ℝ) := t/21613

def tapeScale (t : ℝ) := 1768 * (rate t)^2 / 2

def headScale (t : ℝ) := ((21613:ℝ)^2+154^2-2)/(12*154^2) * (rate t)^2 / 2

def tapeCoin (t : ℝ) (d : Tape.DrawPair) := -(rate t) * ((d.1.val : ℝ) - d.2.val)

def headCoin (t : ℝ) (d : Fin 154 × ZMod q) := rate t / 154 * (err d.2 d.1 : ℝ)

def ctr {m : ℕ} (i : Fin m) : ℝ := i.val - ((m : ℝ)-1)/2

theorem uniform_bound {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (𝔼 i : Fin m, exp (x * ctr i)) ≤ exp (((m : ℝ)^2-1)*x^2/24) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact discrete m hm x

theorem factor {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ)
    (h : X × Y → ℝ) (e : ∀ x y, h (x,y) = f x * g y) :
    (𝔼 u, h u) = (𝔼 x, f x) * (𝔼 y, g y) := by
  rw [expect_prod]
  simp only [e,← mul_expect,← expect_mul]

theorem tape_bound (t x : ℝ) :
    (𝔼 u, exp (x * tapeCoin t u)) ≤ exp (0 + tapeScale t*x^2) := by
  rw [factor (fun i : Fin 103 => exp (-(x*rate t) * ctr i))
    (fun i : Fin 103 => exp (x*rate t * ctr i)) _ (by
      intro i j; rw [← exp_add]; congr 1; unfold tapeCoin ctr; ring)]
  refine (mul_le_mul (uniform_bound (m:=103) (by decide) _)
    (uniform_bound (m:=103) (by decide) _) (expect_nonneg fun _ _ => (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply le_of_eq
  congr 1
  unfold tapeScale
  norm_num
  ring

theorem head_bound {t j : ℝ} (ht : 0 < t) (x : ℝ) (hx : |x| ≤ j) :
    (𝔼 u, exp (x * headCoin t u)) ≤ exp (j*rate t/308 + headScale t*x^2) := by
  let a := x * rate t / 154
  have eq : (𝔼 u, exp (x * headCoin t u)) =
      exp (-a/2) * ((𝔼 i : Fin 154, exp (a * ctr i)) *
        (𝔼 i : Fin 21613, exp (-a * ctr i))) := by
    rw [expect_prod,← mul_assoc,mul_expect _ _ (exp _),expect_mul]
    refine expect_congr rfl fun i _ => ?_
    rw [mul_expect]
    refine Fintype.expect_equiv (ZMod.finEquiv q).symm.toEquiv _ _ fun u => ?_
    rw [← exp_add,← exp_add]
    congr 1
    have hv : ((ZMod.finEquiv q).symm.toEquiv u).val = u.val := rfl
    simp only [a,headCoin,err,ctr,hv,show (154:ℕ)/2 = 77 by decide]
    push_cast
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (uniform_bound (m:=154) (by decide) _)
      (uniform_bound (m:=21613) (by decide) _) (expect_nonneg fun _ _ => (exp_pos _).le)
      (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  unfold a headScale
  have h := mul_le_mul_of_nonneg_right (neg_le_abs x |>.trans hx)
    (show 0 ≤ rate t by unfold rate; positivity)
  push_cast
  linarith only [h]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
