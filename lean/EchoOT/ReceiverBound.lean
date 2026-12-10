module

public import EchoOT.KeyDensityMoment
public import EchoOT.MeasuredFirstFlight
public import EchoOT.ReceiverAdaptive
public import EchoOT.TwoKeySearch
import Mathlib.Tactic.NormNum.Prime

/-!
# The two-key bound throughout the corrupt-receiver replay

The caller keeps both oracle ports. We condition on the independent proof table and
implement its coherent queries locally in the MR19 search experiment. The measured
receiver's first-flight event and its probability are unchanged by this simulation.
-/
public section
namespace EchoOT.ReceiverBound

open Finset ReceiverPrefix ReceiverSwitch ReceiverSwitch.Replay
open scoped BigOperators Classical

variable {q N n width : ℕ} [Fact q.Prime] {Q V Z M : Type}
    [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V] [Fintype Z] [Fintype M]
variable (preFor : Setup q N n → ProofInterface.Prefix (Key q N) Q V Z M width)
    (firstFor : Setup q N n → M → FirstFlight q N)

theorem jointBad_of_density (δ : ℚ) (cap : ℕ) {densityBound : ℝ}
    (density_bound : (𝔼 A : Setup q N n, KeyDensity.badDensity A δ) ≤ densityBound)
    (budget : ∀ A, MeasuredQueries.queries (preFor A).schedule ≤ cap) :
    jointBadProbability preFor firstFor δ ≤
      (2 * (cap : ℝ) + 1) ^ 4 * densityBound := by
  classical
  let loss := (2 * (cap : ℝ) + 1) ^ 4
  rw [jointBadProbability_fixedProof]
  apply Finset.expect_le univ_nonempty
  intro G _
  calc
    _ ≤ 𝔼 A : Setup q N n, loss * KeyDensity.badDensity A δ := by
      apply expect_le_expect
      intro A _
      let pre := preFor A
      let first := firstFor A
      let l := MeasuredFirstFlight.reduced pre first G
      have h := TwoKeySearch.badMass_bound l pre.mr (MeasuredFirstFlight.initial pre) A δ
      dsimp only [l] at h
      simp_rw [MeasuredFirstFlight.badMass_eq] at h
      rw [MeasuredFirstFlight.queries_reduced, MeasuredFirstFlight.initial_unit, one_pow, mul_one] at h
      have density : 0 ≤ KeyDensity.badDensity A δ := by
        unfold KeyDensity.badDensity
        exact expect_nonneg fun _ _ => by split <;> norm_num
      apply h.trans
      apply mul_le_mul_of_nonneg_right _ density
      dsimp only [loss]
      gcongr
      exact_mod_cast budget A
    _ = loss * (𝔼 A : Setup q N n, KeyDensity.badDensity A δ) := (mul_expect ..).symm
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left density_bound (by positivity : 0 ≤ loss)

variable {E L T U Proof PC SC : Type} [Fintype E] [Fintype L] [Fintype T] [Fintype U]
    [Fintype SC] {m ℓ g : ℕ}

open ReceiverSwitch (Statement Bits Coins EchoReplay)
variable (schemeFor : Setup q N n → ProofInterface.Scheme Q V (Statement q N n m g)
    (Bits m × Real.Branches (Coins N m g)) Proof PC SC)
  (replayFor : Setup q N n → M → EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (noSecondFor : Setup q N n →
    ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (D : ZMod q)

variable [Fintype PC]

/-- The corrupt-receiver bound for the measured execution from its genuine second
flight through its split simulator endpoint, including the terminal observer. -/
theorem honest_to_split (security cap : ℕ) {εzk : ℝ}
    (dimension : q ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N)
    (budget : ∀ A, MeasuredQueries.queries (preFor A).schedule ≤ cap)
    (tests : (A : Setup q N n) → AdaptiveProof.Admissible (Key q N) Q V (Statement q N n m g)
      (PackedWitness N m g) Proof width (packedRelation A D))
    (secure : ∀ A, AdaptiveProof.ZeroKnowledge (packedRelation A D) (schemeFor A) (tests A) εzk)
    (admitted : ∀ A w, (tests A).allows
      (adaptiveTest (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D w)) :
    |honestScore schemeFor preFor firstFor replayFor noSecondFor D -
      acceptScore schemeFor preFor firstFor replayFor noSecondFor D ((2 : ℚ) ^ security)⁻¹ .split| ≤
      εzk + (2 * (cap : ℝ) + 1) ^ 4 / 2 ^ (4 * security + 2) + switchCost m ℓ g ((2 : ℚ) ^ security)⁻¹ := by
  have hybrid := honest_to_split_gap schemeFor preFor firstFor replayFor noSecondFor D
    ((2 : ℚ) ^ security)⁻¹ (by positivity) tests secure admitted
  have density_bound := KeyDensity.mean_badDensity_le_sq (q := q) (N := N) (n := n) security dimension
  have search := jointBad_of_density preFor firstFor ((2 : ℚ) ^ security)⁻¹ cap density_bound budget
  rw [mul_one_div] at search
  apply le_trans hybrid
  exact add_le_add (add_le_add (le_refl εzk) search) (le_refl _)

/-- A query-bounded observer class gives an explicit admission criterion. This
specialization assumes zero knowledge even for unbounded local computation. -/
theorem honest_to_split_queryBound (security cap tail : ℕ) {εzk : ℝ}
    (dimension : q ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N)
    (budget : ∀ A, MeasuredQueries.queries (preFor A).schedule ≤ cap)
    (after_budget : ∀ A w h i,
      ((adaptiveTest (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D w).after h i).within tail)
    (secure : ∀ A, AdaptiveProof.ZeroKnowledge (packedRelation A D) (schemeFor A)
      (AdaptiveProof.Admissible.queryBound (K := Key q N) (width := width) (packedRelation A D) (cap + 2 + tail)) εzk) :
    |honestScore schemeFor preFor firstFor replayFor noSecondFor D -
      acceptScore schemeFor preFor firstFor replayFor noSecondFor D ((2 : ℚ) ^ security)⁻¹ .split| ≤
      εzk + (2 * (cap : ℝ) + 1) ^ 4 / 2 ^ (4 * security + 2) +
        switchCost m ℓ g ((2 : ℚ) ^ security)⁻¹ := by
  apply honest_to_split preFor firstFor schemeFor replayFor noSecondFor D security cap
    dimension budget _ secure
  intro A w
  apply adaptiveTest_within (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D w
    (cap + 2 + tail) tail _ (after_budget A w)
  have bound := budget A
  omega

set_option maxRecDepth 64000 in
/-- The modulus in the single-OT example is prime. -/
theorem example_prime : Nat.Prime 469762049 := by norm_num1

set_option exponentiation.threshold 8192 in
/-- The single-OT example in the paper satisfies the second-moment dimension bound. -/
theorem example_dimension : (469762049 : ℕ) ^ (128 + 1) * 2 ^ (6 * 128) ≤ 2 ^ 4485 := by
  norm_num

set_option exponentiation.threshold 1024 in
/-- At 2^80 prefix queries, the non-ZK terms of this replay are less than 79/2^128. -/
theorem example_receiver_loss :
    (2 * ((2 : ℝ) ^ 80) + 1) ^ 4 / 2 ^ (4 * 128 + 2) +
      switchCost 128 128 7 ((2 : ℚ) ^ 128)⁻¹ < 79 / 2 ^ 128 := by
  norm_num [switchCost, PackedRegev.Columns]

end EchoOT.ReceiverBound
