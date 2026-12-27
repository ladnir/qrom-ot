import QromOT.Grouped.EightSharedTheorem

/-! # Query-only bounds for the two one-head schedules

Here x is a normalized *query* cap. Nothing in these inequalities limits
the number of local computation steps or the runtime of the reductions. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open Suite.Encoding Suite.Encoding.Transcript Suite.Encoding.Transcript.MaskGame.Stop
open Protocol
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1900000
set_option maxRecDepth 2800
namespace Rate

theorem seed : (Fintype.card Seed : ℝ) = 2^272 := by
  simp [Seed,Bits]
  norm_num

theorem nonce : (Fintype.card Nonce : ℝ) = 2^576 := by
  simp [Nonce,Bits]
  norm_num

theorem pad : (Fintype.card Pad : ℝ) = 2^576 := by
  simp only [Pad,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  norm_num

theorem root (Q : ℕ) (D : ℝ) (p : ℝ) (hp : 0 < p) (h : p^2 ≤ D) :
    (Q : ℝ) * 2 / √D ≤ Q * 2 / p :=
  div_le_div_of_nonneg_left (by positivity) hp (Real.le_sqrt_of_sq_le h)

theorem rare : rareCost ≤ (2:ℝ)⁻¹ ^ 300 := by
  unfold rareCost
  have h : (2:ℝ)^300 ≤ 2^4930 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [inv_pow,div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith [show 0 < (2:ℝ)^300 by positivity]

variable {Q : ℕ} {x : ℝ} (hlo : 1 ≤ x * 2^128) (hhi : x ≤ 1) (hQ : (Q:ℝ) ≤ x * 2^128)

include hlo hhi hQ in
theorem fresh : freshLoss Q ≤ 4 * (2:ℝ)^384 * x^2 := by
  have hp : 0 < x := by linarith
  let W := x * 2^128
  have hw : 1 ≤ W := hlo
  refine le_trans (b := 4 * W * W^2) ?_ ?_
  · rw [freshLoss_eq]
    split
    · nlinarith [show 1 ≤ W^2 from one_le_pow₀ hw]
    · rename_i h
      have h1 : 1 ≤ (Q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      refine mul_le_mul ?_ ?_ ?_ ?_
      · unfold W; linarith
      · nlinarith [show (Q:ℝ) ≤ W from hQ]
      · nlinarith
      · linarith
  · unfold W
    have he : (2:ℝ)^384 = (2^128)^3 := by norm_num
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hhi (show 0 ≤ 4*(2:ℝ)^128*(2^128)^2*x^2 by positivity)]

include hlo hhi hQ in
theorem packet : MaskGame.Stop.loss Q (x / 2^21) ≤ x / 90000 := by
  have hp : 0 < x := by linarith
  let a := rmsCap^2 / (4*(x/2^21))
  let b := (Q:ℝ) / Fintype.card Pad
  have hb : b ≤ 2⁻¹ ^ (448:ℕ) := by
    unfold b
    rw [pad]
    norm_num
    linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hs : (√a + √b)^2 ≤ 2 * (a + (2:ℝ)⁻¹ ^ 448) := by
    nlinarith [sq_nonneg (√a-√b),Real.sq_sqrt ha,Real.sq_sqrt hb0]
  have hf := mul_le_mul (fresh hlo hhi hQ) hs (sq_nonneg _) (by positivity)
  unfold MaskGame.Stop.loss
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 28))) ?_
  unfold a rmsCap
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  have h2 : x^2 ≤ x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]

theorem odd (S : Suite) (Q : ℕ) :
    Q * (2:ℝ) / √(Fintype.card (LateSlots.Odd S)) ≤ Q * 2 / ((7:ℝ) * 2^135 / 5) := by
  apply root _ _ _ (by positivity)
  rw [odd_size]
  norm_num

theorem salt (Q : ℕ) : Q * (2:ℝ) / √(Fintype.card Salt) ≤ Q * 2 / (2:ℝ)^136 := by
  apply root _ _ _ (by positivity)
  rw [show (Fintype.card Salt : ℝ) = 2^272 from seed]
  norm_num

theorem nonceRate (Q : ℕ) : Q * (2:ℝ) / √(Fintype.card Nonce) ≤ Q * 2 / (2:ℝ)^288 := by
  apply root _ _ _ (by positivity)
  rw [nonce]
  norm_num

include hlo hhi hQ in
theorem receiver (S : Suite) (hg : Fintype.card S.G ≤ 108) :
    receiverLoss S Q (x/2^21) ((2:ℝ)⁻¹ ^ 282) ≤ x/15 := by
  have hp : 0 < x := by linarith
  have hm := mul_le_mul (show (Fintype.card S.G : ℝ) ≤ 108 by exact_mod_cast hg)
    (add_le_add (packet hlo hhi hQ) rare)
    (show 0 ≤ MaskGame.Stop.loss Q (x/2^21) + rareCost by
      unfold MaskGame.Stop.loss rareCost
      rw [freshLoss_eq]
      split
      · positivity
      · rename_i hn
        have h1 : 1 ≤ (Q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have h2 : 0 ≤ (Q:ℝ) - 1 := by linarith
        have h3 : 0 ≤ 4 * (Q:ℝ) - 2 := by linarith
        positivity) (by norm_num)
  unfold receiverLoss LateSlots.cost maskLoss
  have hu : Q * (2:ℝ) / √(Fintype.card Seed) ≤ Q * 2 / (2:ℝ)^136 := salt Q
  linarith only [hlo,hQ,hm,odd S Q,hu,salt Q,nonceRate Q,hp]
theorem padRate (S : Suite) (hg : Fintype.card S.G ≤ 108) :
    PublicRun.padRate S ≤ (2:ℝ)⁻¹ ^ 203 := by
  have hr : rmsCap ≤ (2:ℝ)⁻¹ ^ 214 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  unfold PublicRun.padRate
  refine le_trans (mul_le_mul (show (Fintype.card S.G : ℝ) ≤ 108 by exact_mod_cast hg)
    (mul_le_mul_of_nonneg_left (add_le_add hr rare) (by norm_num : (0:ℝ) ≤ 8))
    (by unfold rmsCap rareCost; positivity) (by norm_num)) ?_
  norm_num

include hQ in
theorem honest (S : Suite) (hg : Fintype.card S.G ≤ 108) :
    PublicRun.loss S Q ((2:ℝ)⁻¹ ^ 282) +
      2 * Fintype.card S.G * ((2:ℝ)⁻¹ ^ 289) ≤ x/16 + (2:ℝ)⁻¹ ^ 201 := by
  unfold PublicRun.loss PublicRun.endpointLoss PublicRun.readCost
  have hu : Q * (2:ℝ) / √(Fintype.card Seed) ≤ Q * 2 / (2:ℝ)^136 := salt Q
  have h : (Fintype.card S.G : ℝ) ≤ 108 := by exact_mod_cast hg
  linarith only [padRate S hg,hQ,odd S Q,hu,h,Nat.cast_nonneg (α := ℝ) Q]

include hQ hhi in
theorem sender :
    Lattice.senderLoss Q ≤ 2*x^2 + (2:ℝ)⁻¹ ^ 40 := by
  have h1 : (Q:ℝ) * 2 / √(Fintype.card Pad) ≤ Q * 2 / (2:ℝ)^288 := by
    apply root _ _ _ (by positivity)
    rw [pad]
    norm_num
  unfold Lattice.senderLoss
  have w : 0 ≤ (Q:ℝ) := by positivity
  have h2 : (Q:ℝ)^2 ≤ (x*2^128)^2 := by gcongr
  linarith only [h1,h2,hQ,hhi]

end Rate
end QromOT.BatchOT.Grouped.Eight
