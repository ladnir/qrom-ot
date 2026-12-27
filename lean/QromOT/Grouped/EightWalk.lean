import QromOT.Grouped.EightFinner

/-! # Quadratic moments of a fair sign walk -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

def walk (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => exp (a*x^2)
  | n+1, x => (walk a n (x+1) + walk a n (x-1))/2

theorem walk_pos (a : ℝ) (n : ℕ) (x : ℝ) : 0 < walk a n x := by
  induction n generalizing x with
  | zero => exact exp_pos _
  | succ n ih => rw [walk]; exact half_pos (add_pos (ih _) (ih _))

private theorem first {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    walk a 1 x ^ 2 ≤ walk a 0 x * walk a 2 x := by
  let f := exp (a*x^2)
  let p := exp (a*(x+1)^2)
  let m := exp (a*(x-1)^2)
  let P := exp (a*(x+1+1)^2)
  let M := exp (a*(x-1-1)^2)
  let r := exp (2*a)
  have h₁ : f*P = p^2*r := by
    unfold f P p r
    rw [pow_two (exp _),← exp_add,← exp_add,← exp_add]
    congr 1; ring
  have h₂ : f*M = m^2*r := by
    unfold f M m r
    rw [pow_two (exp _),← exp_add,← exp_add,← exp_add]
    congr 1; ring
  have h₃ : p*m = f^2*r := by
    unfold f p m r
    rw [pow_two (exp _),← exp_add,← exp_add,← exp_add]
    congr 1; ring
  have hr : 1 ≤ r := Real.one_le_exp (by positivity)
  have h : 0 ≤ p^2+m^2-2*f^2 := by nlinarith [sq_nonneg (p-m),sq_nonneg f]
  simp only [walk,add_sub_cancel_right,sub_add_cancel]
  change ((p+m)/2)^2 ≤ f*(((P+f)/2+(f+M)/2)/2)
  linarith only [h₁,h₂,h₃,mul_nonneg (sub_nonneg.mpr hr) h]

private theorem tangent {a : ℝ} (ha : 0 ≤ a) (x r : ℝ) (n : ℕ) :
    2*r*walk a (n+1) x ≤ r^2*walk a n x + walk a (n+2) x := by
  induction n generalizing x with
  | zero =>
    have hp := walk_pos a 0 x
    apply le_of_mul_le_mul_left _ hp
    norm_num only
    linarith only [first ha x,sq_nonneg (r*walk a 0 x - walk a 1 x)]
  | succ n ih =>
    change 2*r*((walk a (n+1) (x+1) + walk a (n+1) (x-1))/2) ≤
      r^2*((walk a n (x+1)+walk a n (x-1))/2) +
      (walk a (n+2) (x+1)+walk a (n+2) (x-1))/2
    linarith only [ih (x+1),ih (x-1)]

theorem walk_convex {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    2 * log (walk a (n+1) 0) ≤ log (walk a n 0) + log (walk a (n+2) 0) := by
  have h := tangent ha 0 (walk a (n+1) 0 / walk a n 0) n
  have hp := walk_pos a n 0
  field_simp at h
  have k : walk a (n+1) 0 ^ 2 ≤ walk a n 0 * walk a (n+2) 0 := by linarith
  have z := Real.log_le_log (pow_pos (walk_pos _ _ _) 2) k
  rw [Real.log_pow, Real.log_mul hp.ne' (walk_pos _ _ _).ne'] at z
  norm_num at z
  exact z

private theorem chord (f : ℕ → ℝ) (h0 : f 0 = 0)
    (hh : ∀ n, 2*f (n+1) ≤ f n + f (n+2)) {r s : ℕ} (hrs : r ≤ s) :
    (s:ℝ) * f r ≤ r * f s := by
  have inc (n : ℕ) : (n+1:ℝ) * f n ≤ n * f (n+1) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      linarith only [ih,mul_le_mul_of_nonneg_left (hh n) (by positivity : 0 ≤ (n:ℝ)+1)]
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [h0]
  have H : MonotoneOn (fun n : ℕ => f n / (n:ℝ)) (Set.Ici 1) := by
    intro i hi j _ hij
    have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine (ih (Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hi) hj))).trans ?_
      have hj' : (0:ℝ) < j := lt_of_lt_of_le hi' (by exact_mod_cast hj)
      rw [div_le_div_iff₀ hj' (by positivity)]
      push_cast
      linarith only [inc j]
  have h := H hr (hr.trans_le hrs) hrs
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (hr.trans_le hrs))] at h
  linarith only [h]

theorem walk_chord {a : ℝ} (ha : 0 ≤ a) {r s : ℕ} (hrs : r ≤ s) :
    (s:ℝ) * log (walk a r 0) ≤ r * log (walk a s 0) :=
  chord (fun n => log (walk a n 0)) (by simp [walk]) (walk_convex ha) hrs

theorem walk_ge {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (x : ℝ) : 1 ≤ walk a n x := by
  induction n generalizing x with
  | zero => exact Real.one_le_exp (by positivity)
  | succ n ih =>
    rw [walk]
    linarith only [ih (x+1),ih (x-1)]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
