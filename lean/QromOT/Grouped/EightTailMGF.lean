import QromOT.Grouped.EightSigned

/-! # Conditional counting of the last uniform offsets -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback
open scoped Classical
variable {J : Finset Pos}

def tailFactor (j : ℕ) (t : ℝ) :=
  (4*(j:ℝ)/t)^j / j.factorial * exp (-j - 2701*rate t*j)

def meetSet (b : J → Bool) (a : ZRing) :=
  univ.filter fun v => meets b a v

theorem conditional_tail (b : J → Bool) (a : ZRing) (hj : 0 < J.card)
    {t : ℝ} (ht : 0 < t) :
    (𝔼 v, if meets b a v then (1:ℝ) else 0) ≤
      tailFactor J.card t * exp (rate t/308 * project (signs b) a) := by
  let f : (J → ZMod q) → (J → Fin q) := fun v i => flip (b i) (v i)
  have hi : Function.Injective f := fun _ _ h => funext fun i => flip_inj (b i) (congrFun h i)
  let S := (meetSet b a).image f
  let y := 4 * (project (signs b) a / 308) - 10804 * J.card
  have h : ∀ x ∈ S, (∑ i, ((x i).val : ℝ)) + Fintype.card J ≤ y := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [Fintype.card_coe]
    exact (mem_filter.mp hv).2
  have p := simplex S y (t:=rate t/4) (by unfold rate; positivity)
    (by rwa [Fintype.card_coe]) (by decide) h
  simp only [Fintype.card_coe,S,card_image_of_injective _ hi] at p
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,ZMod.card,Fintype.card_coe,
    Nat.cast_pow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans p (le_of_eq ?_)
  unfold tailFactor
  rw [mul_assoc,← exp_add,show (J.card:ℝ) / (rate t / 4 * (q:ℝ)) =
    4 * (J.card:ℝ)/t by unfold rate q; push_cast; ring]
  refine congrArg (fun x : ℝ => (4*(J.card:ℝ)/t)^J.card / J.card.factorial * x) ?_
  apply congrArg exp
  unfold y
  ring

theorem full_restrict (f : (J → ZMod q) → ℝ) :
    (𝔼 u : FieldVector, f (fun i => u i.val)) = 𝔼 v, f v := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => ZMod q)
  refine (Fintype.expect_equiv e _ (fun p => f p.1) (by intro i; rfl)).trans ?_
  rw [expect_prod]
  simp only [Fintype.expect_const]

def hit (J : Finset Pos) (x : Sample) :=
  if J.card * modulus ≤ ∑ i ∈ J, sampleLoss x i then (1:ℝ) else 0

def merge : MainSample × Jitter × FieldVector ≃ Sample where
  toFun := fun ⟨⟨a,r,h,v⟩,j,u⟩ => (a,r,h,j,v,u)
  invFun := fun ⟨a,r,h,j,v,u⟩ => ((a,r,h,v),j,u)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem hit_le (J : Finset Pos) (u : MainSample) (r : Jitter) (v : FieldVector) :
    hit J (merge (u,r,v)) ≤
      ∑ b : J → Bool, if meets b (core u) (fun i => v i.val) then (1:ℝ) else 0 := by
  unfold hit
  split
  · rename_i h
    obtain ⟨b,hb⟩ := sign_witness (J:=J) (core u) r v h
    refine le_trans ?_ (single_le_sum (f:=fun b : J → Bool =>
      if meets b (core u) (fun i => v i.val) then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (mem_univ b))
    exact le_of_eq (ite_eq_left hb).symm
  · exact sum_nonneg (fun _ _ => by split <;> norm_num)

theorem signed_tail {J : Finset Pos} (hj : 0 < J.card) (b : J → Bool)
    {t : ℝ} (p : Tilt J.card t) :
    (𝔼 u : MainSample, 𝔼 v, if meets b (core u) v then (1:ℝ) else 0) ≤
    tailFactor J.card t * exp (intercept J.card t) *
      exp (gradient J.card t * squareSum (signs b)) := by
  rw [mul_assoc,← exp_add]
  have h := core_bound (signs_sq b) (signs_mass b) p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h ?_)
  · rw [mul_expect]
    exact expect_le_expect fun i _ => conditional_tail b (core i) hj p.pos
  · have ht := p.pos
    unfold tailFactor
    positivity

theorem support_bound (hj : 0 < J.card) {t : ℝ} (p : Tilt J.card t) :
    (𝔼 x, hit J x) ≤ (2:ℝ)^J.card * tailFactor J.card t * exp (intercept J.card t) *
      𝔼 b : J → Bool, exp (gradient J.card t * squareSum (signs b)) := by
  rw [← Fintype.expect_equiv merge (fun p => hit J (merge p)) _ (by intro; rfl),expect_prod]
  simp only [expect_prod (X:=Jitter) (Y:=FieldVector)]
  refine le_trans (expect_le_expect (fun u _ => expect_le_expect fun r _ =>
    expect_le_expect fun v _ => hit_le J u r v)) ?_
  have R (b : J → Bool) (u : MainSample) :
      (𝔼 v : FieldVector, if meets b (core u) (fun i => v i.val) then (1:ℝ) else 0) =
        𝔼 v, if meets b (core u) v then (1:ℝ) else 0 :=
    full_restrict (J:=J) (fun v => if meets b (core u) v then (1:ℝ) else 0)
  simp only [Fintype.expect_const,expect_sum_comm,R]
  have H := sum_le_sum (s:=univ) fun b _ => signed_tail hj b p
  rw [← mul_sum] at H
  refine H.trans (le_of_eq ?_)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
