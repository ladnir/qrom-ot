import QromOT.Grouped.EightFSRate

/-! # Statistical loss for both eight-way schedules -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Finset CorruptSender.Proofs Protocol
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1600000


set_option exponentiation.threshold 512
open General.Realization.AsymFS
variable {S : Suite} {k m d : ℕ}

def ScheduleSize (S : Suite) (k m : ℕ) :=
  (Fintype.card S.G,S.n,k,m) = (65,128,4,3456) ∨
    (Fintype.card S.G,S.n,k,m) = (108,256,6,4864)

theorem patterns (h : Fintype.card S.G ≤ 108) :
    Fintype.card (Pattern S) ≤ 2^705296 := by
  have hd : Fintype.card Digit = 8 := by decide
  have hs : Fintype.card Seed = 2^272 := by simp [Seed,Bits,ZMod.card]
  simp only [Pattern, Salt, Labels, Vector, Fintype.card_prod, Fintype.card_fun, hs,
    Fintype.card_fin, hd, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem shape (h : ScheduleSize S k m) :
    (Fintype.card S.G,k,m) = (65,4,3456) ∨ (Fintype.card S.G,k,m) = (108,6,4864) := by
  simp only [ScheduleSize,Prod.mk.injEq] at *
  tauto

set_option exponentiation.threshold 850000

/-- Keep the tweak and check contributions separate. At 108 groups the
tweak contributes at most 6048 units of 2⁻²⁷², and the check at most one. -/
def tightBudget {seeds digests shapes : ℕ} (hs : seeds = 2^288) (hd : digests = 2^416)
    (hp : shapes ≤ 2^705296) : CountBudget 257 seeds digests shapes where
  sliceNum := 6049
  sliceDen := 2^272
  seedCutoff := 2^30 - 1
  seedMoment := 786432
  digestCutoff := 2^159
  digestMoment := 786432
  sliceNum_pos := by decide
  seedCutoff_pos := by decide
  seedSlack := by rw [hs]; decide
  seedUnion := by
    refine (Nat.mul_le_mul_left _ hp).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  digestSlack := by
    rw [hs,hd]
    decide
  digestUnion := by
    rw [hd]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  density := by rw [hd]; decide

def counts (h : ScheduleSize S k m) :
    CountBudget 257 (Fintype.card Challenge) (Fintype.card Digest) (Fintype.card (Pattern S)) :=
  tightBudget (by simp [Challenge,Bits,ZMod.card])
    (by simp [Digest,Bits,ZMod.card])
    (patterns (Shape.EightCounts.room (shape h)).1)

theorem checked (D : CheckSpec S k m) (h : ScheduleSize S k m) (v : Pattern S) :
    (counts h).sliceDen * (univ.filter (badSlice v)).card ≤
      (counts h).sliceNum * Fintype.card (CheckSlice S) := by
  change 2^272 * _ ≤ 6049 * _
  refine ratio D (2^272) 6048 ?_ ?_ v
  · have hπ : Function.Surjective S.π := fun b => ⟨b • S.one,by rw [map_smul,S.odd,smul_eq_mul,mul_one]⟩
    have hk := Separation.card_ker S.π hπ
    rw [show Fintype.card Seed = 2^272 by simp [Seed,Bits,ZMod.card]] at hk
    rw [show Fintype.card Index = 3 by decide]
    have hg := (Shape.EightCounts.room (shape h)).1
    rw [show Nat.choose (2^3) 2 = 28 by decide]
    omega
  · rw [Fintype.card_fun,show Fintype.card Digit = 8 by decide]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))).trans ?_
    have hs := shape h
    generalize Fintype.card S.G = g at *
    simp only [Prod.mk.injEq] at hs
    rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

theorem suffix (M : OutputSpec S d) (h : ScheduleSize S k m) :
    suffixLoss S d ≤ (99/100) * (2:ℝ)⁻¹ ^ 40 := by
  have hd := Fintype.card_congr M.idx
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at hd
  simp only [ScheduleSize,Prod.mk.injEq] at h
  unfold suffixLoss
  apply max_le
  · unfold fewLoss tiny Branches
    rw [Fintype.card_fun,show Fintype.card Digit = 8 by decide,div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rcases h with ⟨he,-⟩|⟨he,-⟩ <;> rw [he] <;> norm_num
  · rw [Shape.EightCounts.correction (by decide)]
    have hd' : 67 ≤ d := by omega
    refine le_trans (b := (2:ℝ)^(-(481:ℝ)/12)) ?_ ?_
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (67:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd'
      linarith
    · apply le_of_pow_le_pow_left₀ (n := 12) (by positivity) (by positivity)
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        show -(481:ℝ)/12 * (12:ℕ) = -((481:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
