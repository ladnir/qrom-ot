import QromOT.Grouped.EightTiltMGF

/-! # A bilinear bound for one polynomial product -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Matrix
open scoped BigOperators
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

theorem expect_product_pi (f : I → Ω → ℝ) :
    (𝔼 x : I → Ω, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum]

theorem conditional_bound (d : Ω → ℝ) (t : I → ℝ) {b α j : ℝ}
    (ht : ∀ i, |t i| ≤ j)
    (hg : ∀ x : ℝ, |x| ≤ j → (𝔼 u, exp (x*d u)) ≤ exp (b + α*x^2)) :
    (𝔼 y : I → Ω, exp (t ⬝ᵥ (d ∘ y))) ≤ exp (Fintype.card I * b + α*normSq t) := by
  simp only [dotProduct,Function.comp_apply,exp_sum]
  rw [expect_product_pi (fun i u => exp (t i*d u))]
  refine (prod_le_prod₀ (fun i _ => expect_nonneg fun u _ => (exp_pos _).le)
    (fun i _ => hg _ (ht i))).trans ?_
  rw [← exp_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  exact le_rfl

def interaction (W : Matrix I I ℝ) (j : ℝ) : Matrix I I ℝ := Wᵀ * W - j • (1 : Matrix I I ℝ)

theorem energy_split (W : Matrix I I ℝ) (j : ℝ) (u : I → ℝ) :
    normSq (W *ᵥ u) = j * normSq u + energy (interaction W j) u := by
  unfold energy interaction
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    ← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,smul_eq_mul]
  simp only [dotProduct,normSq,sq]
  ring

/-- The two quadratic statistics required from a signed convolution. -/
structure Geometry (W : Matrix I I ℝ) (j L R : ℝ) : Prop where
  rows : ∀ i, ∑ k, |W i k| ≤ j
  diagonal : ∀ i, interaction W j i i = 0
  radius : ∀ i, ∑ k, |interaction W j i k| ≤ L
  mass : massSq (interaction W j) = Fintype.card I * R

structure Params (j L α : ℝ) : Prop where
  pos : 0 < α
  size : 0 < L
  tilt : active (α*j) ≤ 21/100
  small : 2*(6/25)*α*L < 1

theorem bilinear {j L R b α : ℝ} {W : Matrix I I ℝ} (geo : Geometry W j L R)
    (p : Params j L α) (d : Ω → ℝ)
    (hg : ∀ x : ℝ, |x| ≤ j → (𝔼 u, exp (x*d u)) ≤ exp (b + α*x^2)) :
    (𝔼 u : I → Fin 32, 𝔼 y : I → Ω, exp ((W *ᵥ (trit ∘ u)) ⬝ᵥ (d ∘ y))) ≤
      exp (Fintype.card I * (b + log (normalizer (α*j)) + slope (6/25) α L * R)) := by
  have hs (i k) : interaction W j i k = interaction W j k i := by
    have h : (interaction W j)ᵀ = interaction W j := by
      simp [interaction,transpose_sub,transpose_mul]
    exact congrArg (fun a : Matrix I I ℝ => a k i) h
  have H := trit_bound p.tilt p.pos p.size p.small hs geo.diagonal geo.radius
  rw [geo.mass] at H
  rw [show (Fintype.card I : ℝ) * (b + log (normalizer (α*j)) + slope (6/25) α L * R) =
      Fintype.card I*b + (Fintype.card I*log (normalizer (α*j)) +
        slope (6/25) α L * (Fintype.card I*R)) by ring,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (exp_pos _).le)
  rw [mul_expect]
  refine expect_le_expect fun u _ => ?_
  have ht (i) : |(W *ᵥ (trit ∘ u)) i| ≤ j := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum ?_) (geo.rows i))
    intro k _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (trit_abs _)
  refine (conditional_bound d _ ht hg).trans ?_
  rw [← exp_add,energy_split W j]
  exact le_of_eq (congrArg exp (by ring))

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
