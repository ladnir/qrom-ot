import QromOT.Grouped.EightCertExponent

/-! # Summing the witness bounds in units of 2⁻¹²⁰ -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
namespace Calc


def num (j : ℕ) (p : Bool) (k : ℕ) :=
  count j p k * (8*j)^j * scale * 2^120

def den (j : ℕ) (e : Entry) := j.factorial * e.t^j * lower e.x

def cost (j : ℕ) (p : Bool) (k : ℕ) (e : Entry) := num j p k / den j e + 1

theorem cost_ok {j s : ℕ} (p : Bool) (k : ℕ) (h : 1 < j) (hs : 0 < s)
    {e : Entry} (v : e.good j s) :
    (budget j p k : ℝ) * massBound j s e.t ≤ (cost j p k e : ℝ) / 2^120 := by
  have ht := v.1
  have hx := v.2.2.2.2.2.2
  have hd : 0 < den j e := by unfold den; positivity
  have hl : 0 < frac (lower e.x) := div_pos (by positivity) scale_pos
  have ht' : 0 < (e.t:ℝ) := by positivity
  have hx' : 0 < (lower e.x:ℝ) := by positivity
  have hF : 0 < (j.factorial:ℝ) := by positivity
  have G := exp_le_exp.mpr (Entry.exponent h v hs)
  rw [exp_neg] at G
  have H := G.trans (inv_anti₀ hl (lower_ok e.x))
  rw [massBound,tailFactor]
  refine le_trans ?_ (div_le_div_of_nonneg_right (up (n:=num j p k) hd)
    (by positivity : (0:ℝ) ≤ 2^120))
  have K := mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤
    (budget j p k:ℝ) * 2^j * ((4*(j:ℝ)/e.t)^j / j.factorial) from by positivity)
  rw [exp_add,exp_add] at K
  refine le_trans (le_of_eq (by ring)) (K.trans ?_)
  rw [num,count_eq,den,frac]
  push_cast
  apply le_of_eq
  rw [div_pow,mul_pow,mul_pow,show (8:ℝ) = 2*4 by norm_num,mul_pow]
  have hu := scale_pos
  field_simp
  norm_num

def certify (j : ℕ) (p : Bool) (f : ℕ → Entry) (k : ℕ → ℕ) :=
  (∀ i : Fin (j-1), (f (i.val+1)).good j (i.val+1) ∧ k (i.val+1) ≤ i.val+1) ∧
    total (fun i => cost j p (k (i+1)) (f (i+1))) (j-1) ≤ endpoint j p * 2^40

instance (j : ℕ) (p : Bool) (f : ℕ → Entry) (k : ℕ → ℕ) : Decidable (certify j p f k) := by
  unfold certify
  infer_instance

theorem certified {j : ℕ} {p : Bool} {f : ℕ → Entry} {k : ℕ → ℕ} (hj : 1 < j)
    (v : certify j p f k) : subsetMean j p ≤ estimate j p := by
  have h := v.2
  rw [total_eq,total_one (fun s => cost j p (k s) (f s))] at h
  rw [mean_fiber j p hj]
  calc
    _ ≤ ∑ s ∈ Icc 1 (j-1), (cost j p (k s) (f s) : ℝ) / 2^120 := by
      refine sum_le_sum fun s hs => ?_
      rw [mem_Icc] at hs
      obtain ⟨hv,hk⟩ := v.1 ⟨s-1,by omega⟩
      dsimp only at hv hk
      rw [Nat.sub_add_cancel hs.1] at hv hk
      exact (bucket_bound p hj hs.1 hk (Entry.setup hj hv).1).trans
        (cost_ok p _ hj hs.1 hv)
    _ ≤ _ := by
      rw [← Finset.sum_div,← Nat.cast_sum]
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity : (0:ℝ) ≤ 2^120)).trans ?_
      rw [estimate]
      push_cast
      exact le_of_eq (by ring)

end Calc

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
